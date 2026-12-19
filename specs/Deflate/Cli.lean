/- deflate-spec: runs the DEFLATE specification on standard input, for testing it.
   Writes the decoded bytes to standard output and `consumed N` to standard error, or
   writes `error NAME` to standard error and exits with 1.
   Copyright (c) 2026 Alan Oursland. MIT License, see LICENSE at the repository root. -/
import Deflate

open Deflate

partial def readAll (s : IO.FS.Stream) (acc : ByteArray) : IO ByteArray := do
  let chunk ← s.read 65536
  if chunk.isEmpty then pure acc else readAll s (acc ++ chunk)

def main : IO UInt32 := do
  let input ← readAll (← IO.getStdin) ByteArray.empty
  match inflate input.toList with
  | .ok d =>
    (← IO.getStdout).write (ByteArray.mk d.output.toArray)
    (← IO.getStderr).putStrLn s!"consumed {d.consumed}"
    pure 0
  | .error e =>
    (← IO.getStderr).putStrLn s!"error {repr e}"
    pure 1
