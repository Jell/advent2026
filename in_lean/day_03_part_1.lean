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
  x : Nat
  y : Nat
deriving BEq, Repr, Hashable

structure Square where
  origin : Coord
  size : Nat
deriving BEq, Repr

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


def findSquaresOfSize (size : Nat) (coords : List Coord) (index : Std.HashSet Coord) (soFar : List Square) : List Square :=
  match coords with
  | [] => soFar
  | ⟨x, y⟩ :: coords' => findSquaresOfSize size coords' index (
     if index.contains ⟨x + size, y⟩ &&
        index.contains ⟨x, y + size⟩ &&
        index.contains ⟨x + size, y + size⟩
     then ⟨⟨x, y⟩, size⟩ :: soFar
     else soFar
   )

def findSquares (forest : Forest) : List Square :=
  Id.run do
     let index := Std.HashSet.ofList forest.trees
     let mut squares : List Square := []
     for size in 1...=forest.size do
       squares := findSquaresOfSize size forest.trees index squares
     return squares

def solve := List.length ∘ findSquares

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day3.txt"
  let forest := parseForest input
  println! s!"Day 03 - Part 1: {solve forest}"
