# Puts a table into a README, between its two benchmark comments:
#
#   into TABLE README.md
[ "$(grep -cE '^<!-- /?benchmark -->$' "$2")" = 2 ] || {
  echo "bench: $2 has no two benchmark comments" >&2
  exit 1
}
new=$(mktemp)
trap 'rm "$new"' EXIT
awk -v table="$1" '
  /^<!-- \/benchmark -->$/ { inside = 0 }
  !inside { print }
  /^<!-- benchmark -->$/ { inside = 1; while ((getline line < table) > 0) print line }
' "$2" >"$new"
cat "$new" >"$2"
