import Lean
import Batteries

def sample := "Seed: abcde
Password start: 60
Password length: 8"

structure Seed where
  offset : Nat
  base : Nat
  key : Vector Char (base + offset + offset)
  baseNonZero : base > 0 ∧ base + offset - 1 > 0
deriving Repr

instance : ToString Seed where
  toString := fun s => s!"{s.base}+2x{s.offset} = {String.ofList s.key.toList}"

def Seed.size (s : Seed): Nat := s.key.size

theorem Seed.size_eq_key_size : ∀ (s : Seed), s.size = s.base + s.offset + s.offset := by
  intro s
  exact Eq.symm (Nat.add_zero ((s.base + s.offset).add s.offset))

structure Config: Type where
  seed : Seed
  start : Nat
  length : Nat
deriving Repr

def parseConfig (s : String) : Config:=
  Id.run do
    let mut seed : Seed := ⟨1, 1, ⟨#['x', 'x', 'x'], by rfl⟩, by simp⟩
    let mut start := 0
    let mut length := 0
    for line in s.lines.toList do
      match line.toString.splitOn ": " with
      | "Seed" :: s :: [] => let chars := s.chars.toArray
                             if h : chars.size > 1
                             then seed := ⟨0, chars.size, ⟨chars, by rfl⟩, ⟨by omega, by omega⟩⟩
      | "Password start" :: s :: [] => if let some n := s.toNat? then start := n
      | "Password length" :: s :: [] => if let some n := s.toNat? then length := n
      | _ => continue

    ⟨seed, start, length⟩

def Seed.extend (seed : Seed) : Seed :=
  let ⟨offset, m, chars, baseNonZero⟩ := seed

  let newCharsHead' := chars.drop offset
  let newCharsHead : Vector Char (m + offset) := Vector.cast (by omega) newCharsHead'

  let newCharsTail' := newCharsHead.take (offset + 1)
  let newCharsTail : Vector Char (offset + 1) := Vector.cast (by omega) newCharsTail'

  let newArray := chars ++ newCharsTail.reverse

  ⟨offset + 1, m + offset - 1, Vector.cast (by omega) newArray, by omega⟩

theorem Seed.extend_size_eq_offset_plus_one : ∀ (s : Seed), s.extend.size = s.size + s.offset + 1 := by
  intro s
  fun_cases Seed.extend
  case case1 => repeat rw [size_eq_key_size]
                simp
                omega

def sampleConfig := parseConfig sample

def Seed.extendToLength (seed : Seed) (n : Nat) : {s : Seed // s.size >= n} :=
  if h : seed.size >= n
  then ⟨seed, h⟩
  else have h1 : seed.extend.size = seed.size + seed.offset + 1 := extend_size_eq_offset_plus_one seed
       have h2 : seed.extend.size > seed.size := by rw [h1]; omega
       have h3 : n - seed.extend.size < n - seed.size := by omega
       extendToLength seed.extend n
termination_by n - seed.size

def Config.password (c : Config): String :=
  Id.run do
    let ⟨seed, _⟩ := c.seed.extendToLength (c.start + c.length + 1)
    let passwordChars := seed.key.extract (c.start - 1) (c.start - 1 + c.length)
    return .ofList passwordChars.toList

def solve (config : Config) : String :=
  config.password

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day8.txt"
  let config := parseConfig input
  println! s!"Day 08 - Part 1: {solve config}"
