# Measures the servers in turns and writes the table into a README, between its
# two benchmark comments:
#
#   bench [README.md]
#
# One server at a time runs on one core, and wrk on cores beside it. Each has to
# meet the benchmark's specifications first, and every answer of a measurement
# has to be a good one. BENCH_ROUNDS (5) and BENCH_SECONDS (3) shorten a trial.
readme=${1:-README.md}
rounds=${BENCH_ROUNDS:-5} seconds=${BENCH_SECONDS:-3}
at=http://127.0.0.1:3000
routes=(user_id serialization deserialization)
work=$(mktemp -d)
server=
trap 'stop; rm -r "$work"' EXIT

say() { echo "bench: $*" >&2; }
fail() {
  say "$@"
  exit 1
}
start() { # NUMBER of the server
  taskset -c "$core" "${starts[$1]}" >"$work/out" 2>&1 &
  server=$!
  for _ in {1..100}; do
    if curl -s -m 1 -o "$work/first" "$at"; then return; fi
    sleep 0.1
  done
  cat "$work/out" >&2
  fail "${labels[$1]} doesn't answer"
}
stop() {
  [ -n "$server" ] || return 0
  kill "$server" 2>/dev/null || true
  wait "$server" || true # it says that it was killed
  server=
}
ticks() { sed 's/.*) //' "/proc/$server/stat" | awk '{ print $12 + $13 }'; } # the server's time on a core
load() { # ROUTE SECONDS: what wrk did
  ROUTE=$contract/.load_scripts/$1.lua taskset -c "$others" \
    wrk -t 4 -c 64 -d "$2s" -s "$lua" "$at" -- "$contract" | tail -n 1
  [ -d "/proc/$server" ] || fail "${labels[$n]} stopped at $1"
}

[ "$(grep -cE '^<!-- /?benchmark -->$' "$readme")" = 2 ] || fail "$readme has no two benchmark comments"
if curl -s -m 1 -o "$work/first" "$at"; then fail "something else is on port 3000"; fi

# the first core for the servers, and one thread of each of the next three
mapfile -t cores < <(lscpu -p=cpu,core,socket | awk -F, '!/^#/ && !seen[$2, $3]++ { print $1 }')
[ ${#cores[@]} -gt 1 ] || fail "needs a core for wrk beside the server's"
core=${cores[0]}
others=$(IFS=,; echo "${cores[*]:1:3}")
if [ ${#cores[@]} -eq 2 ]; then # both threads of the only other one
  others=$(lscpu -p=cpu,core,socket | awk -F, -v one="$others" \
    '!/^#/ { at[$1] = $2 "," $3 } END { for (cpu in at) if (at[cpu] == at[one]) print cpu }' | paste -sd,)
fi

for n in "${!labels[@]}"; do
  start "$n"
  meets "$at" >"$work/meets" || {
    cat "$work/meets" >&2
    fail "${labels[$n]} doesn't meet the specifications"
  }
  stop
done

for ((round = 0; round < rounds; round++)); do
  for ((turn = 0; turn < ${#labels[@]}; turn++)); do
    n=$(((round + turn) % ${#labels[@]}))
    start "$n"
    for route in "${routes[@]}"; do
      load "$route" 1 >"$work/warm"
      before=$(ticks)
      did=$(load "$route" "$seconds")
      wrong=$(jq .errors <<<"$did")
      [ "$wrong" = 0 ] || fail "${labels[$n]}, $route: $wrong bad answers"
      jq -c --arg label "${labels[$n]}" --arg route "$route" \
        --argjson busy "$(($(ticks) - before))" --argjson hz "$(getconf CLK_TCK)" \
        '{$label, $route, rate: (.requests / .seconds), share: ($busy / $hz / .seconds)}' \
        <<<"$did" | tee -a "$work/runs"
    done
    stop
  done
done

machine=" ($(lscpu | sed -nE 's/^Model name: *//p' | sed -nE '1s/ [0-9]+-Core Processor//p; 1p' | sed -n 1p))"
[ -z "${GITHUB_ACTIONS:-}" ] || machine=" of GitHub's runner$machine"
jq -rs --arg ours "${labels[0]}" --arg machine "$machine" --argjson routes "$(jq -cn '$ARGS.positional' --args "${routes[@]}")" \
  -f "$table" "$work/runs" >"$work/table"
awk -v table="$work/table" '
  /^<!-- \/benchmark -->$/ { inside = 0 }
  !inside { print }
  /^<!-- benchmark -->$/ { inside = 1; while ((getline line < table) > 0) print line }
' "$readme" >"$work/readme"
cat "$work/readme" >"$readme"
