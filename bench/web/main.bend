# bench/web: the JSON routes of the web-frameworks benchmark, on ezhttp and
# ezjson.
import Base
import bend-kit-time@0.6.2.0/time.bend as Time
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ezjson@1.10.0.0/main.bend as Json
import ezjson@1.10.0.0/src/value.bend as Value
import ../../main.bend as Http
import ../../src/http.bend as Msg
import ../../src/json.bend as Read
import ../../src/server.bend as Server

# --- replies: a status and a body ---

# a JSON value, or 400 when there is none
def web.reply(value: Maybe<&2, Value.Json>) -> U32 & String:
  match value:
    case None{}:
      (400, "")
    case Some{value}:
      (200, Json.print(value))

# a value when it holds
def web.when(-A: Data, value: A, holds: Bool) -> Maybe<&2, A>:
  match holds:
    case False{}:
      None{}
    case True{}:
      Some{value}

# --- GET /user/{id} and GET /serialization ---

# whether every character of a text fits
def web.all(~fits: Char -> Bool, text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{char, more}:
      Bool.and(fits(char), web.all(~fits, more))

# whether a text is eight characters that fit
def web.eight(~fits: Char -> Bool, +text: String) -> Bool:
  Bool.and(Nat.is_eq(String.length(text), 8n), web.all(~fits, text))

# an object of one text
def web.one(name: String, text: String) -> Value.Json:
  Json.obj([(name, Json.str(text))])

# the id in the path
def web.user(+id: String) -> U32 & String:
  web.reply(web.when(Value.Json, web.one("id", id),
    web.eight(~Char.is_digit, id)))

# the seed a hundred times, when it is one and has the right name
def web.seeds(name: String, +seed: String) -> U32 & String:
  web.reply(web.when(Value.Json,
    Json.arr(List.replicate(Value.Json, 100n, web.one("seed", seed))),
    Bool.and(String.eq(name, "seed"), web.eight(~Char.is_lower, seed))))

# the seed of a query that has nothing else
def web.serialization(parts: List<&2, String>) -> U32 & String:
  match parts:
    case name <> seed <> []:
      web.seeds(Http.unquote_plus(name), Http.unquote_plus(seed))
    case _:
      (400, "")

# --- POST /deserialization ---

# whether a media type is JSON's
def web.is_json(+media: String) -> Bool:
  Bool.or(String.eq(media, "application/json"),
    Bool.or(String.ends_with(media, "+json"),
      Bool.or(String.eq(media, "text/x-json"),
        String.eq(media, "application/jsonrequest"))))

# the first of a text's parts
def web.first(parts: List<&2, String>) -> String:
  match parts:
    case []:
      ""
    case part <> _more:
      part

# the media type of a request
def web.media(headers: List<&2, Msg.Header>) -> String:
  String.to_lower(String.trim(web.first(
    String.split(Msg.headers.find(headers, "content-type"), ';'))))

# a number written with decimals, when they are all 0
def web.exact(parts: List<&2, String>) -> Maybe<&2, U32>:
  match parts:
    case whole <> "000000" <> []:
      U32.read(whole)
    case _:
      None{}

# the whole number a JSON number is: 2, 2.0 and 2e0
def web.whole(raw: String) -> Maybe<&2, U32>:
  do Maybe<&2, U32>:
    text : String <- Json.num.fixed(raw, 6n)
    web.exact(String.split(text, '.'))

# an item's id, 0 to 1000000
def web.id(item: Value.Json) -> Maybe<&2, U32>:
  do Maybe<&2, U32>:
    raw : String <- Json.as_num(Json.get(item, "id"))
    +id : U32 <- web.whole(raw)
    web.when(U32, id, U32.is_le(id, 1000000))

# the sum of the items' ids
def web.sum(items: List<&2, Value.Json>) -> Maybe<&2, U32>:
  match items:
    case []:
      Some{0}
    case item <> more:
      do Maybe<&2, U32>:
        id : U32 <- web.id(item)
        rest : U32 <- web.sum(more)
        return U32.add(id, rest)

# how many items there are and the sum of their ids
def web.told(sum: U32) -> Value.Json:
  Json.obj([("count", Json.num("100")), ("checksum", Json.num(U32.show(sum)))])

# the sum of the ids when there are a hundred items
def web.hundred(+items: Value.Json) -> Maybe<&2, Value.Json>:
  do Maybe<&2, Value.Json>:
    all : Value.Json <- web.when(Value.Json, items,
      Bool.and(Json.is_arr(items), U32.is_eq(Json.len(items), 100)))
    sum : U32 <- web.sum(Json.items(all))
    return web.told(sum)

# what a body says
def web.checksum(body: Bytes.Bytes) -> Maybe<&2, Value.Json>:
  do Maybe<&2, Value.Json>:
    json : Value.Json <- Read.json.parse_octets(body)
    web.hundred(Json.get(json, "items"))

# a body that is JSON, with no query
def web.deserialization(
  json: Bool,
  bare: Bool,
  body: Bytes.Bytes
) -> U32 & String:
  match json bare:
    case False{} _:
      (415, "")
    case True{} False{}:
      (400, "")
    case True{} True{}:
      web.reply(web.checksum(body))

# --- the server ---

# the answer to a request, by its method and the parts of its path
def web.route(
  asked: List<&2, String>,
  query: String,
  headers: List<&2, Msg.Header>,
  body: Bytes.Bytes
) -> U32 & String:
  match asked:
    case "GET" <> "" <> "user" <> id <> []:
      web.user(Http.unquote(id))
    case "GET" <> "" <> "serialization" <> []:
      web.serialization(String.split(query, '='))
    case "POST" <> "" <> "deserialization" <> []:
      web.deserialization(web.is_json(web.media(headers)),
        String.is_empty(query), body)
    case "GET" <> "" <> "" <> []:
      (200, "")
    case "POST" <> "" <> "user" <> []:
      (200, "")
    case _:
      (404, "")

# a reply as the server sends it
def web.sent(now: Time.Instant, reply: U32 & String) -> Server.Answer:
  (status, body) = reply
  Http.text_reply(status,
    [Msg.H{"Date", Maybe.default(&2, String, Time.http_date(now), "")},
      Msg.H{"Content-Type", "application/json"}],
    body)

# one request
def web.handle(_state: Unit, req: Server.Raw) -> IO(Server.Answer):
  Server.Raw{method, +target, headers, body} = req
  do IO<Server.Answer>:
    now : Time.Instant <- Time.now()
    return web.sent(now, web.route(
      method <> String.split(Http.target_path(target), '/'),
      Http.target_query(target), headers, body))

# serve on port 3000 until stopped
@unsafe def main() -> IO(Unit):
  Http.http.serve_forever_octets(~Unit, ~web.handle, Unit{}, "0.0.0.0", 3000, 0,
    60000)
