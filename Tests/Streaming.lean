import Tests.ProofBenchmark

namespace Xylem.Tests.Streaming
open Xylem.Tests.ProofBenchmark

def xy := "libs/net/src/Net/Sse.xy"

-- Compare both the unconsumed state and all outputs. Independent expected
-- values prevent a decoder which ignores its input from passing this test.
def boundaries := r#"core module Main exposing (main)
import Net.Sse

splits : &Array Byte -> Int -> Int -> &(Sse.SseParser, Array Sse.SseEvent) -> Bool
splits bytes i rem expected decreases rem =
  case
    | rem <= 0 -> True
    | otherwise ->
      let a = Slice.toArray (Array.slice bytes 0 i)
          b = Slice.toArray (Array.slice bytes i (Array.length bytes))
          (p, first) = Sse.feedBytes (Sse.new ()) &a
          batch = Sse.feedInto (copy &p, copy &first) &b
          (q, second) = Sse.feedBytes p &b
      in case
        | batch == copy expected && (q, Array.append first second) == copy expected ->
          splits bytes (i + 1) (rem - 1) expected
        | otherwise -> False

bounded : Unit -> Bool
bounded () =
  let a = String.toBytes &"data: a\n\n:"
      b = String.toBytes &"x\ndata: b"
      cap = Array.length &a + Array.length &b
      neg = Sse.limited (-1)
  in case Sse.feedLimited (Sse.limited cap) &a
      | Err _ -> False
      | Ok (st, first) ->
        let ok = Sse.remaining &neg == 0 && Sse.remaining &st == Array.length &b && Array.length &first == 1
        in case Sse.feedLimited st &b
          | Err _ -> False
          | Ok (s, rest) ->
            let exact = Sse.remaining &s == 0 && Array.length &rest == 0 &&
                  Sse.finishLimited (copy &s) == [Sse.SseEvent { event = "message", payload = "b", id = "" }]
            in case Sse.feedLimited s &[]
              | Err _ -> False
              | Ok (last, _) ->
                case Sse.feedLimited last &[10u8]
                  | Err Sse.ResponseTooLarge -> exact && ok
                  | Ok _ -> False

main : Bool
main =
  let xs = String.toBytes &":beat\r\nid:7\r\nevent: t\r\ndata: 😀\r\ndata:  x\r\n\r\ndata\n\nid:\ndata: tail"
      batch = Sse.feedBytes (Sse.new ()) &xs
      all = splits &xs 0 (Array.length &xs + 1) &batch
      single = Array.fold &xs (Sse.new (), []) (\acc b -> Sse.feedInto acc &[copy b])
      (st, out) = copy &batch
      evs = [ Sse.SseEvent { event = "t", payload = "😀\n x", id = "7" }
            , Sse.SseEvent { event = "message", payload = "", id = "7" }
            ]
  in all && single == batch && out == evs &&
     st.pending == String.toBytes &"data: tail" &&
     Sse.finish st == [Sse.SseEvent { event = "message", payload = "tail", id = "" }] &&
     bounded () && Sse.test_sse_parser ()
"#

private def mutations : List (String × String × String × String) :=
  [ ("step_buffer", "b == 10u8", "b == 13u8", "Sse.test_sse_parser ()")
  , ("dispatch_data", "event, payload, id = lastId", "event, payload, id = \"\"", "Sse.test_sse_parser ()")
  , ("data_line", "Array.push curData value", "Array.push curData \"\"", "Sse.test_sse_parser ()")
  , ("event_line", "st | curEvent = value", "st | curEvent = \"\"", "Sse.test_sse_parser ()")
  , ("id_line", "st | lastId = value", "st | lastId = \"\"", "Sse.test_sse_parser ()")
  , ("within_budget", "n > left", "n >= left",
      "case Sse.feedLimited (Sse.limited 1) &[10u8]\n    | Ok _ -> True\n    | Err _ -> False") ]

def run : IO Unit := do
  let deps <- dependencies ["Array", "Char", "StrSlice", "String"]
  let corpus <- loadSourceCorpus "Net.Sse" xy "libs/net/src/Net/Sse.hol" deps
  for name in ["new_empty", "step_lf", "dispatch_empty", "comment", "field_ignored", "blank", "feedBytes_into",
               "feedInto_append", "feedInto_one", "feedInto_empty", "feedBytes_append", "remaining_budget",
               "limited_initial", "oversized", "finish_budget"] do discard <| corpus.requireLaw name
  rediscover corpus
  testMutants corpus mutations

end Xylem.Tests.Streaming
