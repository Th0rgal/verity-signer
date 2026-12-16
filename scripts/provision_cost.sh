#!/usr/bin/env bash
# Relink Lake's host-only provision-cost target with a permutation counter.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
prefix=$(lean --print-prefix)
cat > "$tmp/count.c" <<'EOF'
extern int printf(const char *, ...);
extern void abort(void);
static unsigned long count;
extern void *__real_lp_leankey_LeanKey_Fast_permute(void *);
void *__wrap_lp_leankey_LeanKey_Fast_permute(void *s) {
    ++count;
    return __real_lp_leankey_LeanKey_Fast_permute(s);
}
__attribute__((destructor)) static void report(void) {
    printf("host Keccak-f permutations: %lu\n", count);
    if (count != 1 + 1024 * (5 + 36 * 15 + 6) + 1023 + 2 + 8) abort();
}
EOF
"$prefix/bin/clang" --sysroot "$prefix" -c "$tmp/count.c" -o "$tmp/count.o"
"$prefix/bin/clang" @.lake/build/bin/provision-cost.rsp "$tmp/count.o" \
    -Wl,--wrap=lp_leankey_LeanKey_Fast_permute -o "$tmp/count"
if [[ -n ${HOST_LOADER:-} ]]; then
    "$HOST_LOADER" --library-path "$(dirname "$HOST_LOADER")" "$tmp/count"
else
    "$tmp/count"
fi
