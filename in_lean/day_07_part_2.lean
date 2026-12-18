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

def Coord.toString : Coord → String := fun coord => s!"⟨{coord.x},{coord.y}⟩"

instance : ToString Coord where
  toString := Coord.toString

def Coord.add (a b : Coord) : Coord :=
  ⟨a.x + b.x, a.y + b.y⟩

def Coord.sub (a b : Coord) : Coord :=
  ⟨a.x - b.x, a.y - b.y⟩


instance : Add Coord where
  add := Coord.add

instance : Sub Coord where
  sub := Coord.sub

instance : Neg Coord where
  neg := fun c => ⟨-c.x, -c.y⟩

instance : HMul Coord Nat Coord where
  hMul := fun (c : Coord) (n : Nat) => ⟨c.x * n, c.y * n⟩

instance : HMul Coord Int Coord where
  hMul := fun (c : Coord) (n : Int) => ⟨c.x * n, c.y * n⟩

abbrev Name := String

inductive Instruction : Type where
  | isAt : Name → Coord → Instruction
  | isDistFrom : (Name ⊕ Coord) → Coord → (Name ⊕ Coord) → Instruction
  | isBetween : (Name ⊕ Coord) → (Name ⊕ Coord) → (Name ⊕ Coord) → Instruction
deriving BEq, Repr

def Instruction.toString : Instruction → String
 | .isAt name coord => s!"{name} is at {coord}"
 | .isDistFrom (.inl src) diff (.inl dest) => s!"{src} is {diff} from {dest}"
 | .isDistFrom (.inl src) diff (.inr dest) => s!"{src} is {diff} from {dest}"
 | .isDistFrom (.inr src) diff (.inl dest) => s!"{src} is {diff} from {dest}"
 | .isDistFrom (.inr src) diff (.inr dest) => s!"{src} is {diff} from {dest}"
 | .isBetween (.inl c) (.inl a) (.inl b) => s!"{c} is between {a} and {b}"
 | .isBetween (.inr c) (.inl a) (.inl b) => s!"{c} is between {a} and {b}"
 | .isBetween (.inl c) (.inr a) (.inl b) => s!"{c} is between {a} and {b}"
 | .isBetween (.inr c) (.inr a) (.inl b) => s!"{c} is between {a} and {b}"
 | .isBetween (.inl c) (.inl a) (.inr b) => s!"{c} is between {a} and {b}"
 | .isBetween (.inr c) (.inl a) (.inr b) => s!"{c} is between {a} and {b}"
 | .isBetween (.inl c) (.inr a) (.inr b) => s!"{c} is between {a} and {b}"
 | .isBetween (.inr c) (.inr a) (.inr b) => s!"{c} is between {a} and {b}"

instance : ToString Instruction where
  toString := Instruction.toString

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
         return .isBetween (.inl name) (.inl a) (.inl b)

    if s.contains " from "
    then let spec :: dest :: [] :=  s.splitOn " from " | .none
         let name :: diff :: [] := spec.splitOn " is " | .none
         let dx :: dy :: [] := diff.splitOn "," | .none
         let some x := if dx.contains "+" then (dx.drop 1).toInt? else dx.toInt? | .none
         let some y := if dy.contains "+" then (dy.drop 1).toInt? else dy.toInt? | .none
         return .isDistFrom (.inl name) ⟨x,y⟩ (.inl dest)

    else none

def parseInstructions (s : String) : List Instruction :=
  s.lines.toList.filterMap (parseInstruction? ·.toString)

abbrev Program := List Instruction

instance : ToString Program where
  toString := fun program => String.intercalate "\n" (program.map (·.toString))

inductive Operand : Type where
  | var : Int → Name → Operand
deriving Repr, BEq, Hashable

def Operand.name : Operand → Name
 | .var _ name => name

def Operand.toString : Operand → String
  | .var factor name => s!"({factor} * {name})"

instance : ToString Operand where
  toString := Operand.toString

structure Equal : Type where
  left : List Operand
  right : Coord
deriving Repr, BEq, Hashable

instance : ToString Equal where
  toString := fun ⟨left,right⟩ => String.intercalate " + " (left.map (Operand.toString ·)) ++ " = " ++ right.toString

def Instruction.toEqual (i : Instruction) : Equal :=
  match i with
  | .isAt name coord => ⟨[.var 1 name], coord⟩
  | .isDistFrom src diff dest =>
     Id.run do
       let mut left : List Operand := []
       let mut right : Coord := diff
       -- dest
       match src with
       | .inl srcName => left := .var 1 srcName :: left
       | .inr srcCoord => right :=  right - srcCoord
       -- dest
       match dest with
       | .inl destName => left := .var (-1) destName :: left
       | .inr destCoord => right :=  right + destCoord + right
       return ⟨left, right⟩

  | .isBetween c a b =>
     Id.run do
       let mut left : List Operand := []
       let mut right : Coord := ⟨0,0⟩
       -- c
       match c with
       | .inl cName => left := .var 2 cName :: left
       | .inr cCoord => right := right + (-cCoord * 2)
       -- a
       match a with
       | .inl aName => left := .var (-1) aName :: left
       | .inr aCoord => right := right + aCoord
       -- b
       match b with
       | .inl bName => left := .var (-1) bName :: left
       | .inr bCoord => right := right + bCoord
       return ⟨left, right⟩

def extractNameArray (es : List Equal) : Array Name :=
  let names := Std.HashSet.ofList (es.flatMap (fun e => e.left.map (fun x => x.name)))
  names.toArray

abbrev PivotTableRow (n : Nat) := (Vector Int n) × Coord

instance : Add (PivotTableRow n) where
  add := fun (a b : PivotTableRow n) =>
    let row := a.fst.zipWith (· + ·) b.fst
    let coord := a.snd + b.snd
    ⟨row, coord⟩

instance : Sub (PivotTableRow n) where
  sub := fun (a b : PivotTableRow n) =>
    let row := a.fst.zipWith (· - ·) b.fst
    let coord := a.snd - b.snd
    ⟨row, coord⟩

instance : HMul (PivotTableRow n) Int (PivotTableRow n) where
  hMul := fun (a : PivotTableRow n) (i : Int) =>
    let row := a.fst.map (· * i)
    let coord := a.snd * i
    ⟨row, coord⟩

def PivotTableRow.toString {n : Nat} (p : PivotTableRow n) : String :=
  String.intercalate " " (p.fst.toList.map (fun i => s!"{i}")) ++ " | " ++ p.snd.toString

instance : ToString (PivotTableRow n) where
  toString := PivotTableRow.toString

abbrev PivotTable (n m : Nat) := Vector (PivotTableRow n) m

def PivotTable.toString {n : Nat} (p : PivotTable n m) : String :=
  String.intercalate "\n" (p.toList.map (fun i => s!"{i}"))

instance : ToString (PivotTable n m) where
  toString := PivotTable.toString

def equationsToPivotTable (names : Vector Name n)  : (es : Vector Equal m) → PivotTable n m :=
  fun es =>
    let rows : Vector (PivotTableRow n) m := es.map fun ⟨left, right⟩ =>
      let indices := names.map fun name =>
         let idx := left.findSome? (fun (Operand.var i n) => (if n == name then some i else none))
         if let some i := idx
         then i
         else 0
      Prod.mk indices right
    rows

def leadingZeros (row : PivotTableRow n) : Nat :=
  row.fst.toList.takeWhile (· = 0) |>.length

def Vector.sort (v : Vector α n) (le : α → α → Bool) : Vector α n :=
  ⟨v.toArray.mergeSort le, by simp [Array.size_mergeSort]⟩

def sortByLeadingZeroesDesc (t : PivotTable n m) : PivotTable n m :=
  Vector.sort t fun (a b) => (leadingZeros a) > (leadingZeros b)

def sortByLeadingZeroesAsc (t : PivotTable n m) : PivotTable n m :=
  Vector.sort t fun (a b) => (leadingZeros a) < (leadingZeros b)

def rowEchelon (t : PivotTable n m) : PivotTable n m :=
  Id.run do
    let mut table := t
    if h : m = 0 || n = 0 then return table else
    let mut h : Fin m := ⟨0, by grind⟩
    let mut k : Fin n := ⟨0, by grind⟩
    while h < m && k < n do
      -- argmax
      let mut i_max : Option (Fin m) := none
      let mut v_max : Int := 0
      for i in h...* do
        let v_max' := table[i].fst[k].natAbs
        if v_max' > v_max then i_max := i; v_max := v_max'

      -- if pivot found, swap & proceed
      if let some i_max' := i_max
      then table := table.swap h i_max'
      -- if no pivot row, skip to next
      else if kh : k.toNat + 1 < n then k := ⟨k.toNat + 1, kh⟩; continue else break

      let target := table[h].fst[k]

      -- for all rows below pivot
      for i in h<...* do
        let ref := table[i].fst[k]
        if ref = 0 then continue
        let newRow : PivotTableRow n := (table[i] * target) - (table[h] * ref)
        table := table.set i newRow

      -- increate pivot row and column
      if kh : k.toNat + 1 < n then k := ⟨k.toNat + 1, kh⟩ else break
      if hh : h.toNat + 1 < m then h := ⟨h.toNat + 1, hh⟩ else break
    return table

def backSubstitution (t : PivotTable n m) : PivotTable n m :=
  Id.run do
    let mut table := sortByLeadingZeroesDesc t
    if h : m = 0 || n = 0 then return table else
    let mut h : Fin m := ⟨0, by grind⟩
    while h < m do
      -- pivot column = first non-zero column
      if _ : table[h].fst.countP (· != (0 : Int)) = 1
      then if let some j := table[h].fst.findFinIdx? (· != (0 : Int))
           then -- for all rows below
                let target := table[h].fst[j]
                for i in h<...* do
                  let ref := table[i].fst[j]
                  if ref = 0 then continue
                  let newRow : PivotTableRow n := (table[i] * target) - (table[h] * ref)
                  table := table.set i newRow

      -- increate pivot row
      if hh : h.toNat + 1 < m then h := ⟨h.toNat + 1, hh⟩ else break
    return sortByLeadingZeroesAsc table

def solve (instructions : Program) : Option Coord :=
  --let ⟨values, program⟩ := eval ∅ instructions
do
  let program := instructions
  --let program := parseInstructions sample
  let equalities := program.map (fun i => Instruction.toEqual i)
  let names := (extractNameArray equalities).toVector
  let table := equationsToPivotTable names equalities.toArray.toVector
  let p1 := rowEchelon table
  let p2 := backSubstitution p1
  if p2.size > 0
  then let xidx ← names.findFinIdx? (· = "X")
       let xrow ← p2.findFinIdx? (fun row => row.fst[xidx] != 0)
       let xfact := p2[xrow].fst[xidx]
       let coord := p2[xrow].snd
       return ⟨coord.x / xfact, coord.y / xfact⟩
  else none

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day7.txt"
  let instructions := parseInstructions input
  if let some solution := solve instructions
  then println! s!"Day 07 - Part 2: {solution.x},{solution.y}"
  else println! "Failed to find X"
