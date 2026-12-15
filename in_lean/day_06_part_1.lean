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

def solve (instructions : InstructionSet) : Except String Nat :=
  do
    let nodes := instructions.keys
    let gridSize := nodes.length.sqrt
    let middle := gridSize / 2
    if gridSize ^ 2 != nodes.length then ←.error "invalid grid"
    let any := Std.HashSet.ofList nodes
    let mut grid : Grid := ∅
    for x in List.finRange gridSize do
      for y in List.finRange gridSize do
        grid := grid.insert ⟨x, y⟩ any
    grid := grid.applyInitialConstraints gridSize instructions
    grid := grid.pickOneAt ⟨0, 0⟩ -- seed the loop at the top-left corner
    let ⟨solved, unsolved⟩ ← solveGridLoop instructions ∅ grid
    if ¬ unsolved.isEmpty then ←.error s!"failed to solve, remaining: {unsolved.keys}"
    if let some center := solved.get? ⟨middle,middle⟩
    then return center
    else ←.error "failed to find center"

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day6.txt"
  let instructions := parseInstructions input
  let out := solve instructions
  match out with
  | .error msg => println! s!"Error {msg}"
  | .ok solution => println! s!"Day 06 - Part 1: {solution}"
