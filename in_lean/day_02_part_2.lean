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

abbrev validColorChar  (c : Char) : Prop :=
  (c = 'r' ∨ c = 'o' ∨ c = 'y' ∨ c = 'g' ∨ c = 'b' ∨ c = 'v')

def Color.fromChar : {c : Char // validColorChar c} → Color
 | Subtype.mk val property =>
    if      hr : (val = 'r') then Color.r
    else if ho : (val = 'o') then Color.o
    else if hy : (val = 'y') then Color.y
    else if hg : (val = 'g') then Color.g
    else if hb : (val = 'b') then Color.b
    else if hv : (val = 'v') then Color.v
    else absurd property (by grind)

def listOfCharsToColors : List Char → List Color
 | [] => []
 | c :: cs => if h : validColorChar c
              then Color.fromChar ⟨c, h⟩ :: listOfCharsToColors cs
              else listOfCharsToColors cs


def String.toColors (s : String) : List Color :=
  listOfCharsToColors s.chars.toList

def sample : List Color := "roygbvroygbvroygbvroygbvroygbvroygbvroygbvroygbv".toColors

abbrev ColorsLoop : Type := {waypoints : Array Color // ∀ c : Color, waypoints.contains c}

def loop : ColorsLoop :=
   let completeList : {waypoints : List Color // ∀ c : Color, waypoints.contains c} :=
      ⟨[Color.r, Color.o, Color.y, Color.g, Color.b, Color.v], fun c : Color => by cases c <;> decide⟩
   ⟨Array.mk completeList.val, by simp; exact completeList.property⟩

def colorPosDistance (loop : ColorsLoop) (posA posB : Nat) : Nat :=
  let loopSize := loop.val.size
  match compare posA posB with
  | .eq => loopSize
  | .lt => loopSize - posB + posA
  | .gt => posA - posB

def process (soFar : Nat) (loop : ColorsLoop) : (program : List Color) -> Nat
 | [] => soFar
 | target :: program' => let loopSize := loop.val.size
                         let currentPos := soFar % loopSize
                         let targetPos := loop.val.idxOf target
                         let dist := colorPosDistance loop targetPos currentPos
                         process (soFar + dist) loop program'

def colorDistance (loop : ColorsLoop) (ca : Color) (cb : Color): Nat :=
  let posA := loop.val.idxOf ca
  let posB := loop.val.idxOf cb
  colorPosDistance loop posA posB

def byDistanceToColor (loop : ColorsLoop) (target : Color) : Color → Color → Bool :=
   fun ca cb => colorDistance loop ca target > colorDistance loop cb target

def optimizeProgram (loop : ColorsLoop) (program : List Color) : List Color :=
  program.mergeSort (byDistanceToColor loop Color.r)

def solve := process 0 loop ∘ optimizeProgram loop

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day2.txt"
  let program := input.toColors
  println! s!"Day 02 - Part 2: {solve program}"
