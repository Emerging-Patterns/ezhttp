# Puts the table that .github/workflows/bench.yml measured last into a README:
#
#   bench-latest [README.md]
#
# Without one that was measured the README stays as it is.
readme=${1:-README.md}
table=$(mktemp)
trap 'rm "$table"' EXIT
status=$(curl -sS --retry 3 --max-time 30 -o "$table" -w '%{http_code}' \
  "https://raw.githubusercontent.com/$repository/benchmark/table.md")
case $status in
  200) into "$table" "$readme" ;;
  404) echo "bench: $repository has no table yet" >&2 ;;
  *)
    echo "bench: the table of $repository can't be had: $status" >&2
    exit 1
    ;;
esac
