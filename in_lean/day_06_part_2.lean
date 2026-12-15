import Lean
import Batteries

def sample := "7-8
6-9,8
1-4,6
5-7,6,2
9-2,4
3-1
8-3"

def parseInstructionPairs (input : String) : List (Nat × Nat) :=
  input.lines.toList.flatMap fun line =>
    match line.toString.splitOn "-" with
      | idx :: siblings :: [] =>  siblings.splitOn "," |>.map fun s => ⟨idx.toNat!, s.toNat!⟩
      | _ => []

abbrev InstructionSet := Std.HashMap Nat (Std.HashSet Nat)

instance : ToString InstructionSet where
  toString := fun grid =>
    let lines := grid.toList.map fun ⟨idx, variants⟩ => s!"{idx} => {variants.toList}\n"
    String.join lines

def parseInstructions (input : String) : InstructionSet :=
  let pairs := parseInstructionPairs input
  Id.run do
    let mut nodes : Std.HashMap Nat (Std.HashSet Nat) := ∅
    for ⟨a, b⟩ in pairs do
      nodes := nodes.insertIfNew a ∅
      nodes := nodes.insertIfNew b ∅
      nodes := nodes.modify a (·.insert b)
      nodes := nodes.modify b (·.insert a)
    return nodes

def sampleInstructions := parseInstructions sample

structure Coord : Type where
  x : Int
  y : Int
deriving BEq, Hashable, Repr

def Coord.toString : Coord → String := fun coord => s!"⟨{coord.x},{coord.y}⟩"

instance : ToString Coord where
  toString := Coord.toString

abbrev Grid := Std.HashMap Coord (Std.HashSet Nat)

instance : ToString Grid where
  toString := fun grid =>
    let lines := grid.toList.map fun ⟨coord, variants⟩ => s!"{coord.toString} => {variants.toList}\n"
    String.join lines

abbrev SolvedGrid := Std.HashMap Coord Nat

instance : ToString SolvedGrid where
  toString := fun grid =>
    let lines := grid.toList.map fun ⟨coord, idx⟩ => s!"{coord.toString} => {idx}\n"
    String.join lines

def isCorner (gridSize : Nat) (coord : Coord) : Bool :=
  (coord.x = 0 || coord.x = gridSize - 1) && (coord.y = 0 || coord.y = gridSize - 1)

def isBorder (gridSize : Nat) (coord : Coord) : Bool :=
  (coord.x = 0 || coord.x = gridSize - 1 || coord.y = 0 || coord.y = gridSize - 1) && ¬ isCorner gridSize coord

def isMiddle  (gridSize : Nat) (coord : Coord) : Bool :=
  ¬ (isCorner gridSize coord ||  isBorder gridSize coord)

def isNeighbor (target : Coord) (coord : Coord) : Bool :=
      (coord.x = target.x + 1 && coord.y = target.y)
   || (coord.x = target.x - 1 && coord.y = target.y)
   || (coord.x = target.x     && coord.y = target.y + 1 )
   || (coord.x = target.x     && coord.y = target.y - 1 )

def Grid.updateConstraintByIdx (grid : Grid) (pred : Coord → Bool) (idx : Nat) : Grid :=
  .ofList $ grid.toList.map fun ⟨coord, variants⟩ =>
     if pred coord
     then ⟨coord, variants⟩
     else ⟨coord, variants.erase idx⟩

def Grid.updateConstraintByIntersect (grid : Grid) (pred : Coord → Bool) (set : Std.HashSet Nat) : Grid :=
  .ofList $ grid.toList.map fun ⟨coord, variants⟩ =>
     if pred coord
     then ⟨coord, variants ∩ set⟩
     else ⟨coord, variants.diff set⟩

def Grid.applyInitialConstraints (g : Grid) (gridSize : Nat) (instructions : InstructionSet) : Grid :=
  Id.run do
    let mut grid := g
    for ⟨idx, variants⟩ in instructions.toList do
       match variants.size with
       | 2 => grid := grid.updateConstraintByIdx (isCorner gridSize) idx
       | 3 => grid := grid.updateConstraintByIdx (isBorder gridSize) idx
       | 4 => grid := grid.updateConstraintByIdx (isMiddle gridSize) idx
       | _ => continue
    return grid

def Grid.pickOneAt (grid : Grid) (coord : Coord) : Grid :=
    if let some variants := grid.get? coord
    then let oneVariant := .ofList (variants.toList.take 1)
         grid.updateConstraintByIntersect (· == coord) oneVariant
    else grid

def Grid.extractSolved (grid : Grid) : SolvedGrid × Grid :=
  Id.run do
    let mut solved := ∅
    let mut unsolved := ∅
    for ⟨coord, variants⟩ in grid.toList do
      let variantsArray := variants.toArray
      if _ : variantsArray.size = 1
      then solved := solved.insert coord variantsArray[0]
      else unsolved := unsolved.insert coord variants
    return ⟨solved, unsolved⟩

def solveGridLoop (unprocessedInstructions : InstructionSet) (alreadySolved : SolvedGrid) (grid : Grid) : Except String (SolvedGrid × Grid) :=
  do
    let ⟨newSolved, unsolved⟩ := grid.extractSolved
    let solved := newSolved.union alreadySolved
    let mut nextGrid := unsolved
    let mut instructions := unprocessedInstructions
    for ⟨coord, idx⟩ in newSolved do
       if _ : instructions.contains idx
       then let variants := instructions[idx]
            instructions := instructions.erase idx
            nextGrid := nextGrid.updateConstraintByIntersect (isNeighbor coord) variants
       else .error "instructions gone"
    let ⟨nextRound, _⟩ := nextGrid.extractSolved
    if nextRound.isEmpty -- ensure next round has something to work on by picking the most constrained coord
    then let some ⟨coord, _⟩ := nextGrid.toArray.getMax? fun a b => a.snd.size > b.snd.size
           | return ⟨solved, nextGrid⟩
         nextGrid := nextGrid.pickOneAt coord
    if _ : instructions.size < unprocessedInstructions.size
    then solveGridLoop instructions solved nextGrid
    else return ⟨solved, nextGrid⟩
termination_by unprocessedInstructions.size

def identity : Coord -> Coord | ⟨x, y⟩ => ⟨x, y⟩

def clockwise : Coord → Coord | ⟨x, y⟩ => ⟨y, -x⟩
def counterclockwise : Coord → Coord | ⟨x, y⟩ => ⟨-y, x⟩
def rotate180 : Coord → Coord | ⟨x, y⟩ => ⟨-x, -y⟩

def mirrorX : Coord → Coord | ⟨x, y⟩ => ⟨-x, y⟩
def mirrorY : Coord → Coord | ⟨x, y⟩ => ⟨x, -y⟩
def mirrorDiag : Coord → Coord | ⟨x, y⟩ => ⟨y, x⟩

def Coord.add (a b : Coord) : Coord :=
  ⟨a.x + b.x, a.y + b.y⟩

instance : Add Coord where
  add := Coord.add

def allPossibleTransforms : List (Coord → Coord) :=
  [identity, clockwise, counterclockwise, rotate180].flatMap fun rot =>
     [identity, mirrorX, mirrorY, mirrorDiag].map fun flip =>
        rot ∘ flip

structure Triangle : Type where
  a : Coord
  b : Coord
  c : Coord
deriving Repr

def findTranslation? (t1 t2 : Triangle) : Option Coord :=
  match t1, t2 with
  | ⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩ =>
     let dx := a2.x - a1.x
     let dy := a2.y - a1.y
     if dx >= 0 &&
        dy >= 0 &&
        b2.x - b1.x = dx && c2.x - c1.x = dx &&
        b2.y - b1.y = dy && c2.y - c1.y = dy
     then some ⟨dx, dy⟩
     else none

def findTransform? (source target : Triangle) : Option (Coord → Coord) :=
  match source with
  | ⟨⟨x1, y1⟩,⟨x2, y2⟩,⟨x3, y3⟩⟩ =>
     allPossibleTransforms.findSome? fun r =>
       let sourceRotated : Triangle := ⟨r ⟨x1, y1⟩,r ⟨x2, y2⟩,r ⟨x3, y3⟩⟩
       if let some t := findTranslation? sourceRotated target
       then some ((· + t) ∘ r)
       else none

def lookupCoord (solved : List (Coord × Nat)) (idx : Nat): Except String Coord :=
  do let some coord := solved.findSome? fun ⟨c, i⟩ => if i == idx then some c else none
       | ←.error s!"failed to find coord for id {idx}"
     return coord

def solve (instructions : InstructionSet) : Except String Coord :=
  do
    -- solve grid
    let nodes := instructions.keys
    let gridSize := nodes.length.sqrt
    let middle := gridSize / 2
    if gridSize ^ 2 != nodes.length then ←.error "invalid grid"
    let any := Std.HashSet.ofList nodes
    let mut grid : Grid := ∅
    for x in List.finRange gridSize do
      for y in List.finRange gridSize do
        grid := grid.insert (⟨x, y⟩) any
    grid := grid.applyInitialConstraints gridSize instructions
    grid := grid.pickOneAt ⟨0, 0⟩
    let ⟨solved, unsolved⟩ ← solveGridLoop instructions ∅ grid
    if ¬ unsolved.isEmpty then ←.error s!"failed to solve, remaining: {unsolved.keys}"

    -- figure out transform
    let centerOffset : Coord := ⟨-middle,-middle⟩
    let solvedCentered : List (Coord × Nat) := solved.toList.map (fun ⟨coord, idx⟩ => ⟨coord + centerOffset, idx⟩)
    let coord1 ← lookupCoord solvedCentered 1
    let coord2 ← lookupCoord solvedCentered 2
    let coord3 ← lookupCoord solvedCentered 3
    let sourceTriangle : Triangle := ⟨coord1, coord2, coord3⟩
    --let targetTriangle : Triangle := ⟨⟨11,20⟩, ⟨10,22⟩,⟨12,20⟩⟩
    let targetTriangle : Triangle := ⟨⟨47,30⟩, ⟨29,59⟩,⟨56,35⟩⟩
    let some transform := findTransform? sourceTriangle targetTriangle
     |  ←.error "failed to find transform"

    -- calculate
    let coord2026 ← lookupCoord solvedCentered 2026
    return transform coord2026

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day6.txt"
  let instructions := parseInstructions input
  let out := solve instructions
  match out with
  | .error msg => println! s!"Error {msg}"
  | .ok solution => println! s!"Day 06 - Part 2: {solution.x},{solution.y}"
