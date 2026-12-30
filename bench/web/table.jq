# The benchmark's part of a README, of all measurements: the middle one of each
# server on each route. One whose server had more than a tenth of its core left
# says how much it did at least.
def middle(f): map(f) | sort | .[length / 2 | floor];
def number: floor | tostring
  | [while(length > 0; .[:-3]) | .[-3:]] | reverse | join(",");
def cell: (if middle(.share) < 0.9 then "≥ " else "" end) + (middle(.rate) | number);

. as $runs
| [$runs | group_by(.label)[] | . as $its | {
    label: $its[0].label,
    first: ($its | map(select(.route == $routes[0])) | middle(.rate)),
    cells: [$routes[] as $route | $its | map(select(.route == $route)) | cell]
  }]
| sort_by(-.first)
| [
    "",
    "Requests per second on one core\($machine), for the JSON routes of [web-frameworks](https://github.com/the-benchmarker/web-frameworks/blob/master/SCENARIO.md):",
    "",
    "| | Dynamic routing | JSON serialization | JSON deserialization |",
    "| :-- | --: | --: | --: |",
    (.[] | (if .label == $ours then "**" else "" end) as $bold
      | "| " + ([.label, .cells[]] | map($bold + . + $bold) | join(" | ")) + " |"),
    ""
  ]
| .[]
