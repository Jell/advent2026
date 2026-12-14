import Lean
import Batteries

def sample := "[9] [*9] [/2] [1->9] [oct] [bksp]"

inductive Button : Type where
  | append : Nat → Button
  | mult : Nat → Button
  | div : Nat → Button
  | swap : String → String → Button
  | octal : Button
  | bksp : Button
deriving Repr

abbrev Display := Array Nat

def parseButton? (input : String) : Option Button :=
  match input.toList with
  | '[':: d ::']' :: [] => .some (.append d.toString.toNat!)
  | '['::'o'::'c'::'t'::']' :: [] => .some .octal
  | '['::'b'::'k'::'s'::'p'::']' :: [] => .some .bksp
  | '['::'*':: d ::']' :: [] => .some (.mult d.toString.toNat!)
  | '['::'/':: d ::']' :: [] => .some (.div d.toString.toNat!)
  | '[':: a :: '-'::'>':: b ::']' :: [] => .some (.swap a.toString b.toString)
  | _ => none

def run (state : Nat) (command : Button) : Nat :=
  match command with
  | .append n => state * 10 + n
  | .mult n => state * n
  | .div n => state / n
  | .swap a b => state.repr |>.replace a b |>.toNat!
  | .octal => Nat.toDigits 8 state |> String.ofList |>.toNat!
  | .bksp => state / 10

def eval (initialState : Nat) (commands : List Button) : Nat :=
  Id.run do
    let mut state := initialState
    for command in commands do
      state := run state command
    return state

def parseButtons (input : String) : List Button :=
  input.splitToList (·.isWhitespace) |>.filterMap parseButton?

def sampleButtons := parseButtons sample

def step (startingOutcomes : Std.HashSet (Fin 10000)) (buttons : List Button) : Std.HashSet (Fin 10000) :=
  startingOutcomes.toList.flatMap (fun state =>
    buttons.filterMap (fun button =>
      let newState := run state.toNat button
      if h : newState < 10000
      then some (⟨newState, h⟩ : Fin 10000)
      else none
    )
  ) |> .ofList

def set_of_all_fin_10000 := Std.HashSet.ofList (List.finRange 10000)

def explore (remainingStates : Std.HashSet (Fin 10000)) (currentStates : Std.HashSet (Fin 10000)) (buttons : List Button) : Std.HashSet (Fin 10000) :=
  if remainingStates.isEmpty
  then currentStates -- covered the entire Fin 10000 space!
  else let newStates := step currentStates buttons
       let newRemainingState := remainingStates.diff newStates
       if newRemainingState.size < remainingStates.size
       then explore newRemainingState (currentStates ∪ newStates) buttons
       else currentStates
termination_by remainingStates.size

def solve (buttons : List Button) : Nat :=
   buttons |> explore set_of_all_fin_10000 (Std.HashSet.ofList [0]) |>.toList |>.foldl (fun mem i => mem + i.toNat) 0

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day5.txt"
  let buttons := parseButtons input
  println! s!"Day 05 - Part 2: {solve buttons}"
