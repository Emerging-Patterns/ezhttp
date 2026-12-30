-- What a run of wrk did, as a line of JSON. The requests are made by the
-- benchmark's own script for the route, $ROUTE.
dofile(os.getenv("ROUTE"))
function done(summary)
  local e = summary.errors
  io.write(string.format("{\"requests\":%d,\"seconds\":%f,\"errors\":%d}\n", summary.requests,
    summary.duration / 1e6, e.connect + e.read + e.write + e.status + e.timeout))
end
