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

partial def explore (startingOutcomes : Std.HashSet Nat) (buttons : List Button)  : Std.HashSet Nat :=
  Id.run do
    let mut outcomes := startingOutcomes
    for state in startingOutcomes.toList do
      for command in buttons do
        let newState := run state command
        if newState < 10000 then outcomes := outcomes.insert newState
    if outcomes == startingOutcomes
    then return outcomes
    else return explore outcomes buttons

def solve (buttons : List Button) : Nat :=
   buttons |> explore (Std.HashSet.ofList [0]) |>.toList |>.sum

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day5.txt"
  let buttons := parseButtons input
  println! s!"Day 05 - Part 2: {solve buttons}"
