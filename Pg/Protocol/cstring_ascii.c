#include <lean/lean.h>

/* Keep this bound in sync with Pg.Protocol.asciiCStringScanLimit. */
enum { ascii_cstring_scan_limit = 8192 };

LEAN_EXPORT lean_obj_res pg_lean_ascii_cstring(b_lean_obj_arg bytes, size_t offset) {
    assert(lean_is_sarray(bytes) && lean_sarray_elem_size(bytes) == 1);
    const size_t size = lean_sarray_size(bytes);
    if (offset >= size) return lean_box(0);

    const uint8_t *data = lean_sarray_cptr(bytes) + offset;
    const size_t remaining = size - offset;
    const size_t budget = remaining < ascii_cstring_scan_limit ? remaining : ascii_cstring_scan_limit;
    for (size_t length = 0; length < budget; ++length) {
        const uint8_t byte = data[length];
        if (byte == 0) {
            /* Every preceding byte is ASCII, so its byte and character counts
             * agree. The constructor copies the bytes from the borrowed array. */
            lean_object *text = lean_mk_string_unchecked((const char *)data, length, length);
            lean_object *pair = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(pair, 0, text);
            lean_ctor_set(pair, 1, lean_usize_to_nat(offset + length + 1));
            lean_object *some = lean_alloc_ctor(1, 1, 0);
            lean_ctor_set(some, 0, pair);
            return some;
        }
        if (byte >= 128) return lean_box(0);
    }
    return lean_box(0);
}
