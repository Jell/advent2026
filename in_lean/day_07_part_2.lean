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

instance : HDiv Coord Nat Coord where
  hDiv := fun (c : Coord) (n : Nat) => ⟨c.x / n, c.y/n⟩

instance : HMul Coord Nat Coord where
  hMul := fun (c : Coord) (n : Nat) => ⟨c.x * n, c.y * n⟩

instance : HDiv Coord Int Coord where
  hDiv := fun (c : Coord) (n : Int) => ⟨c.x / n, c.y/n⟩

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
         return if a < b
                then .isBetween (.inl name) (.inl a) (.inl b)
                else .isBetween (.inl name) (.inl b) (.inl a)

    if s.contains " from "
    then let spec :: dest :: [] :=  s.splitOn " from " | .none
         let name :: diff :: [] := spec.splitOn " is " | .none
         let dx :: dy :: [] := diff.splitOn "," | .none
         let some x := if dx.contains "+" then (dx.drop 1).toInt? else dx.toInt? | .none
         let some y := if dy.contains "+" then (dy.drop 1).toInt? else dy.toInt? | .none
         return if name < dest
                then .isDistFrom (.inl name) ⟨x,y⟩ (.inl dest)
                else .isDistFrom (.inl dest) ⟨-x,-y⟩ (.inl name)

    else none

def parseInstructions (s : String) : List Instruction :=
  s.lines.toList.filterMap (parseInstruction? ·.toString)

abbrev Program := List Instruction

instance : ToString Program where
  toString := fun program => String.intercalate "\n" (program.map (·.toString))

def substitute (varName : Name) (varCoord : Coord) (instruction : Instruction) : Instruction :=
  match instruction with
   | .isAt _ _ => instruction
   | .isDistFrom src diff dest =>
      Id.run do
        let mut src' := src
        let mut dest' := dest
        -- src
        if let .inl srcName := src
        then if srcName = varName
             then src' := .inr varCoord
        -- dest
        if let .inl destName := dest'
        then if destName = varName
             then dest' := .inr varCoord
        -- merge
        match src', dest' with
         | .inl name, .inr coord => .isAt name (coord + diff)
         | .inr coord, .inl name => .isAt name (coord - diff)
         | _, _ => .isDistFrom src' diff dest'
   | .isBetween c a b =>
      Id.run do
        let mut newA := a
        let mut newB := b
        let mut newC := c
        -- branch a
        if let .inl nameA := newA
          then if nameA = varName
               then newA := .inr varCoord
        -- branch b
        if let .inl nameB := newB
          then if nameB = varName
               then newB := .inr varCoord
        -- branch c
        if let .inl nameC := newC
          then if nameC = varName
               then newC := .inr varCoord
        -- merge
        match newC, newA, newB with
        | .inl name, .inr coordA, .inr coordB => return .isAt name ((coordA + coordB) / 2)
        | .inr coordC, .inl name, .inr coordB => return .isAt name ((coordC * 2) - coordB)
        | .inr coordC, .inr coordA, .inl name => return .isAt name ((coordC * 2) - coordA)
        | _, _, _ => return .isBetween newC newA newB

abbrev Values := (Std.HashMap Name Coord)

instance : ToString Values where
  toString := fun vals => String.intercalate "\n" (vals.toList.map fun ⟨name, coord⟩ => s!"{name} => {coord}")

def eval (v : Values) (instructions : Program) : Values × Program :=
  Id.run do
    let mut values : Values := v
    let mut program : Program := []
    for instruction in instructions do
      match instruction with
       | .isAt name coord => values := values.insert name coord
       | _ => program := instruction :: program
    for ⟨name, coord⟩ in values do
      program := program.map fun instruction => substitute name coord instruction
    if program.length < instructions.length
    then let ⟨values', program'⟩ := eval values program
         return ⟨values ∪ values', program'⟩
    else return ⟨values, program⟩
termination_by instructions.length

def extractVariables (instruction : Instruction) : Std.HashSet Name :=
  match instruction with
  | .isAt name _ => Std.HashSet.ofList [name]
  | .isDistFrom (.inl a) _ (.inl b) => Std.HashSet.ofList [a, b]
  | .isDistFrom (.inr _) _ (.inl b) => Std.HashSet.ofList [b]
  | .isDistFrom (.inl a) _ (.inr _) => Std.HashSet.ofList [a]
  | .isDistFrom (.inr _) _ (.inr _) => Std.HashSet.ofList []
  | .isBetween (.inl c) (.inr _) (.inr _) => Std.HashSet.ofList [c]
  | .isBetween (.inl c) (.inr _) (.inl b) => Std.HashSet.ofList [b, c]
  | .isBetween (.inl c) (.inl a) (.inr _) => Std.HashSet.ofList [a, c]
  | .isBetween (.inl c) (.inl a) (.inl b) => Std.HashSet.ofList [a, b, c]
  | .isBetween (.inr _) (.inr _) (.inr _) => Std.HashSet.ofList []
  | .isBetween (.inr _) (.inr _) (.inl b) => Std.HashSet.ofList [b]
  | .isBetween (.inr _) (.inl a) (.inr _) => Std.HashSet.ofList [a]
  | .isBetween (.inr _) (.inl a) (.inl b) => Std.HashSet.ofList [a, b]


inductive Operand : Type where
  | var : Int → Name → Operand
deriving Repr, BEq, Hashable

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

def Equal.variableNames (e : Equal) : Std.HashSet Name :=
  .ofList (e.left.map fun (.var _ name) => name)

def findRelatedEquals (names : Std.HashSet Name) (es : List Equal) : List Equal :=
  Id.run do
    let mut related : List Equal := []
    let mut unrelated : List Equal := []
    let mut newNames : Std.HashSet Name := ∅
    for e in es do
      let variableNames := e.variableNames
      if (names ∩ variableNames).isEmpty
      then unrelated := e :: unrelated
      else newNames := newNames ∪ (variableNames.diff names)
           related := e :: related
    if _ : unrelated.length < es.length
    then if ¬newNames.isEmpty
         then return related ++ findRelatedEquals newNames unrelated
    return related
 termination_by es.length

def extractNameArray (initial : Array Name) (es : List Equal) : Array Name :=
  Id.run do
    let mut seen : Std.HashSet Name := .ofArray initial
    let mut index := initial
    for ⟨vars, _⟩ in es do
      for .var _ name in vars do
        if seen.contains name then continue
        seen := seen.insert name
        index := index.push name
    return index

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

instance : HDiv (PivotTableRow n) Int (PivotTableRow n) where
  hDiv := fun (a : PivotTableRow n) (i : Int) =>
    let row := a.fst.map (· / i)
    let coord := a.snd / i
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
    let mut table := sortByLeadingZeroesAsc t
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
        if ref.natAbs >= target.natAbs
        then let f := ref / target
             let newRow : PivotTableRow n := ⟨
               (table[i].fst.zip table[h].fst).map fun ⟨a, b⟩ => a - (b * f),
               table[i].snd - (table[h].snd * f)
             ⟩
             table := table.set i newRow
        else let f := target / ref
             let newRow : PivotTableRow n := ⟨
               (table[i].fst.zip table[h].fst).map fun ⟨a, b⟩ => (a * f) - b,
               (table[i].snd * f) - table[h].snd
             ⟩
             table := table.set i newRow

      -- increate pivot row and column
      if kh : k.toNat + 1 < n then k := ⟨k.toNat + 1, kh⟩ else break
      if hh : h.toNat + 1 < m then h := ⟨h.toNat + 1, hh⟩ else break
    return sortByLeadingZeroesAsc table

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
                  if ref.natAbs >= target.natAbs
                  then let f := ref / target
                       let newRow : PivotTableRow n := ⟨
                         (table[i].fst.zip table[h].fst).map fun ⟨a, b⟩ => a - (b * f),
                         table[i].snd - (table[h].snd * f)
                       ⟩
                       table := table.set i newRow
                  else let f := target / ref
                       let newRow : PivotTableRow n := ⟨
                         (table[i].fst.zip table[h].fst).map fun ⟨a, b⟩ => (a * f) - b,
                         (table[i].snd * f) - table[h].snd
                       ⟩
                       table := table.set i newRow

      -- increate pivot row
      if hh : h.toNat + 1 < m then h := ⟨h.toNat + 1, hh⟩ else break
    return sortByLeadingZeroesAsc table

def solve (instructions : Program) : Option Coord :=
  --let ⟨values, program⟩ := eval ∅ instructions
do
  --let program := instructions
  let program := parseInstructions sample
  let equalities := program.map (fun i => Instruction.toEqual i)
  let names := (extractNameArray #[] equalities).toVector
  dbg_trace names.toArray
  let table := equationsToPivotTable names equalities.toArray.toVector
  let p1 := rowEchelon table
  let p2 := backSubstitution p1
  dbg_trace p2
  if p2.size > 0
  then let xrow ← p2[7]?
       let xfact ← xrow.fst[8]?
       return xrow.snd / xfact
  else none

  dbg_trace p2
  some ⟨0,0⟩
  --values.get? "X"

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day7.txt"
  let instructions := parseInstructions input
  if let some solution := solve instructions
  then println! s!"Day 07 - Part 2: {solution.x},{solution.y}"
  else println! "Failed to find X"

#eval main
