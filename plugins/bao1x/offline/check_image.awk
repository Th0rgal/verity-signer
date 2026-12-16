# Consume the complete llvm-nm listing of a linked firmware image.
NF != 3 || $1 !~ /^[[:xdigit:]]+$/ || $2 !~ /^[A-Za-z]$/ || $2 == "U" ||
    $3 ~ /malloc|calloc|realloc|lean_alloc|lean_apply|(^|_)free([.@]|$)/ ||
    (extra != "" && $3 ~ extra) {
    print "rejected firmware symbol record: " $0 > "/dev/stderr"
    exit 1
}
$2 == "T" && $3 == "_start" { starts++ }
END { if (starts != 1) exit 1 }
