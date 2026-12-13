import Lean
import Batteries

inductive Color : Type where
  | r : Color
  | o : Color
  | y : Color
  | g : Color
  | b : Color
  | v : Color
  deriving Repr, BEq, Hashable

def colorSet : Std.HashSet Color := Std.HashSet.ofList [.r, .o, .y, .g, .b, .v]

abbrev Barcode := List (Std.HashSet Color)

abbrev Pattern := {pattern : Array (Std.HashSet Color) // pattern.size > 0}

def parseBarcode (input : String) : Barcode :=
  input.chars.toList.map (fun c =>
    match c with
    | 'r' => .ofList [Color.r]
    | 'o' => .ofList [Color.o]
    | 'y' => .ofList [Color.y]
    | 'g' => .ofList [Color.g]
    | 'b' => .ofList [Color.b]
    | 'v' => .ofList [Color.v]
    | _ => colorSet
  )

def scan (pattern : Pattern) (barcode : Barcode) : Option Pattern :=
  match barcode with
  | [] => pattern
  | code :: rest =>
     let head := pattern.val[0]
     let overlap := head.inter code
     if overlap.isEmpty
     then none
     else scan ⟨(pattern.val.drop 1).push overlap, by grind⟩ rest

def patternOfSize : {n : Nat // n > 0} → Pattern
  | n => ⟨.replicate n.val colorSet, by grind⟩

def smallestPattern : Barcode → Pattern
| barcode =>
  Id.run do
    for n in 0...barcode.length do
      match scan (patternOfSize ⟨n + 1, by simp⟩) barcode with
      | .none => continue
      | .some pattern => return pattern
    return patternOfSize ⟨barcode.length + 1, by simp⟩

def solve (barcodes : List Barcode) : Nat :=
  barcodes
  |>.map ((·.val.size) ∘ smallestPattern)
  |>.foldl Nat.add 0

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day4.txt"
  let barcodes := input.lines.map (parseBarcode ∘ toString) |>.toList
  println! s!"Day 04 - Part 1: {solve barcodes}"
