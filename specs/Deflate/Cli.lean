/- deflate-spec: runs the DEFLATE or zlib specification on standard input, for testing it.
   Writes the decoded bytes to standard output and `consumed N` to standard error, or
   writes `error NAME` to standard error and exits with 1.

     deflate-spec                       a raw DEFLATE stream (RFC 1951)
     deflate-spec --zlib                a zlib stream (RFC 1950), with no preset dictionary
     deflate-spec --zlib --dictionary F a zlib stream, with the preset dictionary in file F

   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import Deflate

open Deflate

partial def readAll (s : IO.FS.Stream) (acc : ByteArray) : IO ByteArray := do
  let chunk ← s.read 65536
  if chunk.isEmpty then pure acc else readAll s (acc ++ chunk)

def succeed (output : List UInt8) (consumed : Nat) : IO UInt32 := do
  (← IO.getStdout).write (ByteArray.mk output.toArray)
  (← IO.getStderr).putStrLn s!"consumed {consumed}"
  pure 0

def reject {ε : Type} [Repr ε] (e : ε) : IO UInt32 := do
  (← IO.getStderr).putStrLn s!"error {repr e}"
  pure 1

def main (args : List String) : IO UInt32 := do
  let input := (← readAll (← IO.getStdin) ByteArray.empty).toList
  match args with
  | [] =>
    match inflate input with
    | .ok d => succeed d.output d.consumed
    | .error e => reject e
  | ["--zlib"] | ["--zlib", "--dictionary", _] =>
    let dictionary ← match args with
      | [_, _, path] => pure (some (← IO.FS.readBinFile path).toList)
      | _ => pure none
    match Zlib.decompress dictionary input with
    | .ok d => succeed d.output d.consumed
    | .error e => reject e
  | _ =>
    (← IO.getStderr).putStrLn "usage: deflate-spec [--zlib [--dictionary FILE]]"
    pure 2
