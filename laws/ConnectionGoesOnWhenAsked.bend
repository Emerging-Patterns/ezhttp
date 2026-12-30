# For every version and every set of Connection fields, the client's request
# leaves its connection open exactly when RFC 9112 §9.3 says so: an HTTP/1.1
# request unless one of its Connection options is `close`, an HTTP/1.0 one
# only with the option `keep-alive` and no `close`, and one of any other
# version never. The options of all its Connection fields are one list
# (RFC 9110 §5.3), told apart by commas; the case they are written in and the
# blanks around them do not matter (§7.6.1), nor does where in the list one
# stands. A request that does not leave it open is answered, and the
# connection ends.
#
# also rests on: laws/ReplyEndsWhereItSays.bend (what the reply says of it)
import Base
import ../src/http.bend as Http
import ../src/next.bend as Next

# LAW (RFC 9112 §9.3): HTTP/1.1 goes on unless told to close
law asked_now:
  for +options: List<&2, String>
  {Next.next.asked("HTTP/1.1", options)
    == Bool.not(Next.next.option(options, "close")) : Bool}

# LAW (RFC 9112 §9.3): HTTP/1.0 goes on only when asked to, and not when told
# to close as well
law asked_old:
  for +options: List<&2, String>
  {Next.next.asked("HTTP/1.0", options)
    == Bool.and(Bool.not(Next.next.option(options, "close")),
      Next.next.option(options, "keep-alive")) : Bool}

# LAW: no other version goes on
law asked_other:
  for +version: String
  for +options: List<&2, String>
  for e: {False{} == String.eq(version, "HTTP/1.1") : Bool}
  for f: {False{} == String.eq(version, "HTTP/1.0") : Bool}
  {Next.next.asked(version, options) == False{} : Bool}

# LAW: a request that does not leave its connection open has nothing after it
law unasked_ends:
  for +before: String
  for +ls: List<&2, String>
  for +after: String
  for e: {False{} == Next.next.asked(Http.version.of(Http.first(ls)),
    Http.head.values(Http.head.rest(ls), "connection")) : Bool}
  {Next.next.lined(before, ls, after) == Next.Ends{} : Next.Next}

# --- the options of the Connection fields ---

# LAW (RFC 9110 §5.3): an option is found in whichever field it stands
law option_found:
  for before: List<&2, String>
  for +v: String
  for +after: List<&2, String>
  for +name: String
  for +e: {True{} == Next.next.item(String.split(v, ','), name) : Bool}
  {Next.next.option(List.append(&2, String, before, v <> after), name)
    == True{} : Bool}

# LAW (RFC 9110 §5.6.1, §7.6.1): and at whichever place of its list, in any
# case, the blanks around it left out
law item_found:
  for before: List<&2, String>
  for +item: String
  for +after: List<&2, String>
  for +name: String
  for +e: {True{} == String.eq(String.to_lower(Http.blanks.trim(item)), name)
    : Bool}
  {Next.next.item(List.append(&2, String, before, item <> after), name)
    == True{} : Bool}

# LAW: a field adds the options of its own list, and no others
law option_adds:
  for +v: String
  for vs: List<&2, String>
  for +name: String
  {Next.next.option(v <> vs, name)
    == Bool.or(Next.next.item(String.split(v, ','), name),
      Next.next.option(vs, name)) : Bool}

# LAW: an item is an option when it is that word, and not when it only holds
# it
law item_adds:
  for +item: String
  for items: List<&2, String>
  for +name: String
  {Next.next.item(item <> items, name)
    == Bool.or(String.eq(String.to_lower(Http.blanks.trim(item)), name),
      Next.next.item(items, name)) : Bool}
