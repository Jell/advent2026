import Lean
import Batteries

def sample : Array Nat := #[57, 57, 55, 57, 76, 78, 57, 45, 43, 78, 43, 76, 43, 78, 57, 45, 57, 76, 43, 43, 76]

def solve (ids : Array Nat) : Nat :=
  ids
  |>.groupByKey (fun n => n)
  |>.toArray
  |>.qsort (fun a b => a.snd.size > b.snd.size)
  |>.take 3
  |>.foldl (fun mem pair => mem * pair.fst) 1

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day1.txt"
  let ids := input.lines.map (·.toNat!) |>.toArray
  println! s!"Day 01 - Part 1: {solve ids}"
