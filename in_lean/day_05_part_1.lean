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

def cartesian : List (List α) -> List (List α)
 | [] => [[]]
 | xs :: xss => xs.flatMap fun x => (cartesian xss).map fun tail => x :: tail

def tryAllTheButtonsUpTo (n : Nat) (buttons : List Button) : Std.HashSet Nat :=
  Id.run do
    let mut outcomes : Std.HashSet Nat := .ofList [0]
    for i in 0...=n do
       for combo in List.replicate i buttons |> cartesian do
          outcomes := outcomes.insert (eval 0 combo)
    return outcomes

def solve (buttons : List Button) : Nat :=
   buttons |> tryAllTheButtonsUpTo 3 |>.toList |>.sum

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day5.txt"
  let buttons := parseButtons input
  println! s!"Day 05 - Part 1: {solve buttons}"
