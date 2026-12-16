#!/usr/bin/env bash
# Reproducible connection-pool throughput benchmark.
#
#   scripts/pg-pool-bench.sh [17|18]
#
# By default this starts a disposable loopback server with a random password.
# Set PG_URL to benchmark an existing server instead.  The Lean driver accepts
# these optional environment overrides:
#
#   PG_POOL_BENCH_WARMUP_MS   (default 1000)
#   PG_POOL_BENCH_DURATION_MS (default 8000)
#   PG_POOL_BENCH_WORKERS     (default 64)
#   PG_POOL_BENCH_TRIALS      (default 3)
#   PG_POOL_BENCH_ACQUIRE_TIMEOUT_MS (default 0; ceiling mode)
#   PG_POOL_BENCH_SIZES       (default 1,2,4,8,16,32,64)
#   PG_POOL_BENCH_DIRECT_SIZE (default 0; set equal to WORKERS to compare
#                              one dedicated connection per worker)
#   LEAN_NUM_THREADS           (default unset; Lean's hardware-derived default)
#
# On Linux each trial and case median also reports process-wide user+system
# CPU per successful request.  This is collected from /proc/self/stat and does
# not require perf, a profiler, or an additional native benchmark dependency.
# Pin LEAN_NUM_THREADS to compare runs with the same Lean scheduler width; the
# benchmark config line records either that value or `hardware-default`.
set -euo pipefail

VERSION="${1:-17}"
PORT="${PG_POOL_BENCH_PORT:-54400}"
NAME="pg-lean-pool-bench-$$"
STARTED_CONTAINER=0

case "$VERSION" in
  17|18) ;;
  *)
    echo "unsupported PostgreSQL version: $VERSION (expected 17 or 18)" >&2
    exit 2
    ;;
esac

cleanup() {
  if [[ "$STARTED_CONTAINER" -eq 1 ]]; then
    docker rm -f "$NAME" >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

if [[ -n "${PG_URL:-}" ]]; then
  URL="$PG_URL"
  echo "benchmarking caller-supplied PG_URL"
else
  command -v docker >/dev/null || {
    echo "docker is required unless PG_URL points at an existing server" >&2
    exit 2
  }
  password="$(od -An -N24 -tx1 /dev/urandom | tr -d '[:space:]')"
  POSTGRES_PASSWORD="$password" docker run --rm -d --name "$NAME" -p "127.0.0.1:${PORT}:5432" \
    -e POSTGRES_PASSWORD "postgres:${VERSION}" \
    -c max_connections=200 >/dev/null
  STARTED_CONTAINER=1
  URL="postgres://postgres:${password}@127.0.0.1:${PORT}/postgres"

  for _ in $(seq 1 120); do
    if docker exec "$NAME" pg_isready -h 127.0.0.1 -U postgres >/dev/null 2>&1; then
      break
    fi
    sleep 0.25
  done
  if ! docker exec "$NAME" pg_isready -h 127.0.0.1 -U postgres >/dev/null 2>&1; then
    echo "postgres did not become ready" >&2
    docker logs "$NAME" >&2 || true
    exit 1
  fi
fi

echo "building optimized benchmark"
bazel build -c opt //Integration:pg_pool_bench

echo "running benchmark"
PG_URL="$URL" bazel run -c opt --noshow_progress //Integration:pg_pool_bench
