#include <lean/lean.h>
#include <string.h>

#ifdef _WIN32
#include <winsock2.h>
typedef HANDLE pg_fd;
#else
#include <errno.h>
#include <sys/socket.h>
typedef int pg_fd;

static int shutdown_direction(int fd, int how) {
    int rc;
    do {
        rc = shutdown(fd, how);
    } while (rc < 0 && errno == EINTR);
    return rc == 0 || errno == ENOTCONN ? 0 : errno;
}
#endif

/* Lean links libuv but its installed headers do not include uv.h. Only use
 * libuv's public descriptor accessor, never the layout of a uv_tcp_t. */
struct uv_handle_s;
/* On ELF the shared Lean runtime may itself import libuv. Let the
 * dynamic loader resolve the symbol from that same dependency. */
#ifdef __ELF__
#pragma weak uv_fileno
#endif
extern int uv_fileno(const struct uv_handle_s *handle, pg_fd *fd);

/* The captured Lean socket keeps the descriptor alive until shutdown
 * returns. Only the runtime may close it or release its pending requests. */
static lean_obj_res abort_socket(lean_obj_arg socket, lean_obj_arg fd, lean_obj_arg world) {
    (void)world;
#ifdef _WIN32
    int rc = shutdown((SOCKET)lean_unbox_usize(fd), SD_BOTH);
    int error = rc == 0 ? 0 : WSAGetLastError();
    if (error == WSAENOTCONN) error = 0;
#else
    /* After a peer FIN, Darwin can return ENOTCONN from SHUT_RDWR
     * before disabling writes. Always attempt both halves. */
    int sock = (int)lean_unbox_usize(fd);
    int error = shutdown_direction(sock, SHUT_RD);
    int write_error = shutdown_direction(sock, SHUT_WR);
    if (!error) error = write_error;
#endif
    lean_dec(fd);
    lean_dec(socket);
    if (error) return lean_io_result_mk_error(lean_decode_io_error(error, NULL));
    return lean_io_result_mk_ok(lean_box(0));
}

/* Call once on a bound, idle socket, before starting any asynchronous I/O.
 * Lean 4.35 runtime/uv/tcp.h stores the uv_tcp_t pointer as the first member
 * of lean_uv_tcp_socket_object. Copy just that pointer. No libuv handle
 * fields are accessed concurrently with the event loop during cancellation. */
LEAN_EXPORT lean_obj_res pg_lean_tcp_abort_action(lean_obj_arg socket) {
    const struct uv_handle_s *handle;
    memcpy(&handle, lean_get_external_data(socket), sizeof(handle));
    pg_fd fd;
    if (!uv_fileno || uv_fileno(handle, &fd) != 0) {
        lean_dec(socket);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("cannot obtain PostgreSQL socket descriptor")));
    }
    lean_object *action = lean_alloc_closure((void *)abort_socket, 3, 2);
    lean_closure_set(action, 0, socket);
    lean_closure_set(action, 1, lean_box_usize((size_t)fd));
    return lean_io_result_mk_ok(action);
}
