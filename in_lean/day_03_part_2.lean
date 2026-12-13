import Lean
import Batteries

def sample1a := "#...#
.....
.....
.....
#...#"

def sample1b := ".#..#
.....
.....
.#..#
....."

def sample1c := ".....
.....
.##..
.##..
....."

def sample1d := "#.###
.##.#
##.##
.#.#.
.##.#"

structure Coord where
  x : Int
  y : Int
deriving BEq, Repr, Hashable

structure Rotation where
  offsetTopRight : Coord
  offsetBottomRight : Coord
  offsetBottomLleft : Coord
deriving Repr

structure Square where
  origin : Coord
  rotation : Rotation
deriving Repr

structure Forest where
  size : Nat
  trees : List Coord
deriving Repr

def parseForest (m : String) : Forest :=
  Id.run do
    let lines := m.lines.toList
    let mut coords : Array Coord := #[]
    for (line, li) in lines.zipIdx do
      for (c, ci) in line.chars.toList.zipIdx do
        if c == '#' then coords := coords.push ⟨ci, li⟩
    return ⟨lines.length, coords.toList⟩


def findSquaresOfSize (rotation : Rotation) (coords : List Coord) (index : Std.HashSet Coord) (soFar : List Square) : List Square :=
  match coords with
  | [] => soFar
  | ⟨x, y⟩ :: coords' => findSquaresOfSize rotation coords' index (
     if index.contains ⟨x + rotation.offsetTopRight.x, y + rotation.offsetTopRight.y⟩ &&
        index.contains ⟨x + rotation.offsetBottomRight.x, y + rotation.offsetBottomRight.y⟩ &&
        index.contains ⟨x + rotation.offsetBottomLleft.x, y + rotation.offsetBottomLleft.y⟩
     then ⟨⟨x, y⟩, rotation⟩ :: soFar
     else soFar
   )
def rotationsOfSize (n : Nat) : List Rotation :=
  Id.run do
    let mut rotations : List Rotation := []
    for offset in 0...=n-1 do
      rotations := ⟨⟨n - offset, offset⟩, ⟨n - 2*offset, n⟩, ⟨-offset, n - offset⟩⟩ :: rotations
    return rotations

def findSquares (forest : Forest) : List Square :=
  Id.run do
     let index := Std.HashSet.ofList forest.trees
     let mut squares : List Square := []
     for size in 1...=forest.size do
       for rotation in rotationsOfSize size do
          squares := findSquaresOfSize rotation forest.trees index squares
     return squares

def solve := List.length ∘ findSquares

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day3.txt"
  let forest := parseForest input
  println! s!"Day 03 - Part 2: {solve forest}"
