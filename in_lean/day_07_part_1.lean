import Lean
import Batteries

def sample := "A is at 10606,13707
B is +17,-161 from A
C is -91,+60 from D
E is at 10379,13888
G is +0,-0 from H
SHOVEL is between F and C
F is at 9960,13817
D is between E and B"

structure Coord : Type where
  x : Int
  y : Int
deriving BEq, Hashable, Repr

instance : ToString Coord where
  toString := fun coord => s!"⟨{coord.x},{coord.y}⟩"

def Coord.add (a b : Coord) : Coord :=
  ⟨a.x + b.x, a.y + b.y⟩

instance : Add Coord where
  add := Coord.add

abbrev Name := String

inductive Instruction : Type where
  | isAt : Name → Coord → Instruction
  | isDistFrom : Name → Coord → (Name ⊕ Instruction) → Instruction
  | isBetween : Name → (Name ⊕ Instruction) → (Name ⊕ Instruction) → Instruction
deriving BEq, Repr

def Instruction.depth : Instruction → Nat
 | .isAt _ _ => 1
 | .isDistFrom _ _ (.inl _) => 1
 | .isDistFrom _ _ (.inr dest) => Instruction.depth dest + 1
 | .isBetween _ (.inr a) (.inr b) => (max (Instruction.depth a) (Instruction.depth b)) + 1
 | .isBetween _ (.inr a) (.inl _) => Instruction.depth a + 1
 | .isBetween _ (.inl _) (.inr b) => Instruction.depth b + 1
 | .isBetween _ (.inl _) (.inl _) => 1

theorem instruction_depth_is_dist_from_dest_gt_dest_depth :
   ∀ (s : String) (c : Coord) (i : Instruction), (Instruction.isDistFrom s c (Sum.inr i)).depth > i.depth := by
   intro s c i
   fun_induction Instruction.depth
   case case1 _ _ => exact Nat.one_lt_succ_succ 0
   case case2 _ _ _ => exact Nat.one_lt_succ_succ 0
   case case3 _ _ _ ih => exact Nat.add_lt_of_lt_sub ih
   case case4 _ a b _ _ => exact Nat.lt_add_one (max a.depth b.depth + 1)
   case case5 _ a _ ih => exact Nat.add_lt_of_lt_sub ih
   case case6 _ _ b ih => exact Nat.add_lt_of_lt_sub ih
   case case7 _ _ _ => exact Nat.one_lt_succ_succ 0

theorem instruction_depth_is_between_a_dest_b_dest_from_gt_a_depth :
  ∀ (s : Name) (a b : Instruction), (Instruction.isBetween s (Sum.inr a) (Sum.inr b)).depth > a.depth := by
  intro s a b
  have : ∀ (a b : Nat), a ≤ Max.max a b := by exact fun a b => Nat.le_max_left a b
  rw [Instruction.depth]
  exact Nat.lt_succ_of_le (this a.depth b.depth)

theorem instruction_depth_is_between_a_dest_b_name_from_gt_a_depth :
  ∀ (s b: Name) (a: Instruction), (Instruction.isBetween s (Sum.inr a) (Sum.inl b)).depth > a.depth := by
  intro s a b
  rw [Instruction.depth]
  exact Nat.lt_add_one b.depth

theorem instruction_depth_is_between_a_dest_b_dest_from_gt_b_depth :
  ∀ (s : Name) (a b: Instruction), (Instruction.isBetween s (Sum.inr a) (Sum.inr b)).depth > b.depth := by
  intro s a b
  have : ∀ (a b : Nat), b ≤ Max.max a b := by exact fun a b => Nat.le_max_right a b
  rw [Instruction.depth]
  exact Nat.lt_succ_of_le (this a.depth b.depth)

theorem instruction_depth_is_between_a_name_b_dest_from_gt_b_depth :
  ∀ (s a: Name) (b: Instruction), (Instruction.isBetween s (Sum.inl a) (Sum.inr b)).depth > b.depth := by
  intro s a b
  rw [Instruction.depth]
  exact Nat.lt_add_one b.depth

def parseInstruction? (s : String) : Option Instruction :=
  do
    if s.contains " is at "
    then let name :: coords :: [] :=  s.splitOn " is at " | .none
         let sx :: sy :: [] := coords.splitOn "," | .none
         let some x := sx.toNat? | .none
         let some y := sy.toNat? | .none
         return .isAt name ⟨x, y⟩

    if s.contains " is between "
    then let name :: bounds :: [] :=  s.splitOn " is between " | .none
         let a :: b :: [] := bounds.splitOn " and " | .none
         return .isBetween name (.inl a) (.inl b)

    if s.contains " from "
    then let spec :: dest :: [] :=  s.splitOn " from " | .none
         let name :: diff :: [] := spec.splitOn " is " | .none
         let dx :: dy :: [] := diff.splitOn "," | .none
         let some x := if dx.contains "+" then (dx.drop 1).toInt? else dx.toInt? | .none
         let some y := if dy.contains "+" then (dy.drop 1).toInt? else dy.toInt? | .none
         return .isDistFrom name ⟨x,y⟩ (.inl dest)

    else none

def parseInstructions (s : String) : List Instruction :=
  s.lines.toList.filterMap (parseInstruction? ·.toString)

abbrev Program := List Instruction

def substitute (varName : Name) (varCoord : Coord) (instruction : Instruction) : Instruction :=
  match instruction with
   | .isAt _ _ => instruction
   | .isDistFrom name diff dest =>
      Id.run do
        let mut dest' := dest
        if let .inr destInstruction := dest
        then have : (Instruction.isDistFrom name diff (Sum.inr destInstruction)).depth > destInstruction.depth := by
               exact instruction_depth_is_dist_from_dest_gt_dest_depth name diff destInstruction
             dest' := .inr (substitute varName varCoord destInstruction)
        if let .inl destName := dest'
        then if destName = varName
             then dest' := .inr (.isAt varName varCoord)
        match dest' with
         | .inr (.isAt _ coord) => .isAt name (coord + diff)
         | _ => .isDistFrom name diff dest'
   | .isBetween name a b =>
      Id.run do
        let mut newA := a
        let mut newB := b
        -- branch a
        if let .inr instructionA := a
        then have : instructionA.depth < (Instruction.isBetween name (Sum.inr instructionA) b).depth := by
               cases b
               case inr val => exact instruction_depth_is_between_a_dest_b_dest_from_gt_a_depth name instructionA val
               case inl val => exact instruction_depth_is_between_a_dest_b_name_from_gt_a_depth name val instructionA
             newA := .inr (substitute varName varCoord instructionA)
        if let .inl nameA := newA
          then if nameA = varName
               then newA := .inr (.isAt varName varCoord)
        -- branch b
        if let .inr instructionB := b
        then have : instructionB.depth < (Instruction.isBetween name a (Sum.inr instructionB)).depth := by
                cases a
                case inr val => exact instruction_depth_is_between_a_dest_b_dest_from_gt_b_depth name val instructionB
                case inl val => exact instruction_depth_is_between_a_name_b_dest_from_gt_b_depth name val instructionB
             newB := .inr (substitute varName varCoord instructionB)
        if let .inl nameB := newB
          then if nameB = varName
               then newB := .inr (.isAt varName varCoord)
        -- merge
        match newA, newB with
        | .inr (.isAt _ coordA), .inr (.isAt _ coordB) => return .isAt name ⟨(coordA.x + coordB.x) / 2,(coordA.y + coordB.y) / 2⟩
        | _, _ => return .isBetween name newA newB
termination_by instruction.depth

abbrev Values := (Std.HashMap Name Coord)

instance : ToString Values where
  toString := fun vals => String.intercalate "\n" (vals.toList.map fun ⟨name, coord⟩ => s!"{name} => {coord}")

def eval (instructions : Program) : Values × Program :=
  Id.run do
    let mut values : Values := ∅
    let mut program : Program := []
    for instruction in instructions do
      match instruction with
       | .isAt name coord => values := values.insert name coord
       | _ => program := instruction :: program
    for ⟨name, coord⟩ in values do
      program := program.map fun instruction => substitute name coord instruction
    if program.length < instructions.length
    then let ⟨values', program'⟩ := eval program
         return ⟨values ∪ values', program'⟩
    else return ⟨values, program⟩
termination_by instructions.length

def solve (instructions : Program) : Option Coord :=
  let ⟨values, _⟩ := eval instructions
  values.get? "SHOVEL"

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day7.txt"
  let instructions := parseInstructions input
  if let some solution := solve instructions
  then println! s!"Day 07 - Part 1: {solution.x},{solution.y}"
  else println! "Failed to find a SHOVEL"
