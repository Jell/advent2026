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
  seedWithZeroOffset : seed.offset = 0
deriving Repr

def parseConfig (s : String) : Config:=
  Id.run do
    let mut seed : {s : Seed // s.offset = 0} := ⟨⟨0, 2, ⟨#['x', 'x'], by rfl⟩, by simp⟩, by decide⟩ -- default seed
    let mut start := 0
    let mut length := 0
    for line in s.lines.toList do
      match line.toString.splitOn ": " with
      | "Seed" :: s :: [] => let chars := s.chars.toArray
                             if h : chars.size > 1
                             then seed := ⟨⟨0, chars.size, ⟨chars, by rfl⟩, ⟨by omega, by omega⟩⟩, by simp⟩
      | "Password start" :: s :: [] => if let some n := s.toNat? then start := n
      | "Password length" :: s :: [] => if let some n := s.toNat? then length := n
      | _ => continue

    ⟨seed, start, length, seed.property⟩

def Seed.extend (seed : Seed) : Seed :=
  let ⟨offset, m, chars, baseNonZero⟩ := seed

  let newCharsHead' := chars.drop offset
  let newCharsHead : Vector Char (m + offset) := Vector.cast (by omega) newCharsHead'

  let newCharsTail' := newCharsHead.take (offset + 1)
  let newCharsTail : Vector Char (offset + 1) := Vector.cast (by omega) newCharsTail'

  let newArray := chars ++ newCharsTail.reverse

  ⟨offset + 1, m + offset - 1, Vector.cast (by omega) newArray, by omega⟩

theorem Seed.extend_offset_eq_offset_plus_one : ∀ (s : Seed), s.extend.offset = s.offset + 1 := by
  intro s
  fun_cases Seed.extend
  case case1 => simp

theorem Seed.extend_size_eq_offset_plus_one : ∀ (s : Seed), s.extend.size = s.size + s.offset + 1 := by
  intro s
  fun_cases Seed.extend
  case case1 => repeat rw [size_eq_key_size]
                simp
                omega


def step (s : Seed) (h : s.offset = 0): (n : Nat) → Seed
| 0 => s
| n + 1 => Seed.extend (step s h n)

theorem step_n_offset_eq_n :
  ∀ (s : Seed) (h : s.offset = 0) (n : Nat),
    (step s h n).offset = n := by
   intro s h n
   fun_induction step
   case case1 => rw [h]
   case case2 n' ih => rw [Seed.extend_offset_eq_offset_plus_one]
                       rw [ih]

def triangle (n : Nat): Nat := (n * (n + 1)) / 2

theorem triangle_n_succ_eq_triangle_n_plus_n_succ : ∀ (n : Nat), triangle (n + 1) = triangle n + n + 1 := by
  intro n
  induction n
  case zero => decide
  case succ n ih => rw [ih]
                    repeat rw [triangle]
                    grind

theorem step_size_n_eq_base_plus_triangle_n :
  ∀ (s : Seed) (h : s.offset = 0) (n : Nat),
    (step s h n).size = s.base + triangle n := by
    intro s h n
    fun_induction step
    case case1 => fun_cases triangle
                  rw [Seed.size_eq_key_size]
                  rw [h]
    case case2 n' ih => rw [triangle_n_succ_eq_triangle_n_plus_n_succ]
                        rw [Seed.extend_size_eq_offset_plus_one]
                        rw [step_n_offset_eq_n]
                        rw [ih]
                        grind

def sampleConfig := parseConfig sample

def smallestStepCalc (n base : Nat) : Nat :=
  if n = base then 0
  else if n <= base then 0
  else let square := (8 * (n - base)) + 1
       let squareRoot :=  Nat.sqrt square
       if squareRoot ^ 2 = square
       then (squareRoot - 1) / 2
       else (squareRoot - 1) / 2 + 1

--- START: AI Generated ---
/-- If `8d + 1` is the square of `r`, then `d` is the triangular number `T((r - 1) / 2)`. -/
theorem tri_of_sq (d r : Nat) (h : r ^ 2 = 8 * d + 1) :
    (r - 1) / 2 * ((r - 1) / 2 + 1) / 2 = d := by
  generalize hk : (r - 1) / 2 = k
  cases Nat.mod_two_eq_zero_or_one r with
  | inl even => -- impossible, since r² would be a multiple of 4
    exfalso
    generalize hm : r / 2 = m
    have hr : r = 2 * m := by omega
    have e : r ^ 2 = 4 * (m * m) := by rw [hr]; grind
    omega
  | inr odd =>
    have hr : r = 2 * k + 1 := by omega
    have e : r ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hr]; grind
    omega

/-- `d` is at most the next triangular number, `T((r - 1) / 2 + 1)`. -/
theorem tri_of_lt (d r : Nat) (h : 8 * d + 1 < (r + 1) * (r + 1)) :
    d ≤ ((r - 1) / 2 + 1) * ((r - 1) / 2 + 2) / 2 := by
  generalize hk : (r - 1) / 2 = k
  have hr : r + 1 ≤ 2 * k + 3 := by omega
  have hm := Nat.mul_le_mul hr hr
  have e : (2 * k + 3) * (2 * k + 3) = 4 * ((k + 1) * (k + 2)) + 1 := by grind
  omega

/-- Triangular numbers don't decrease. -/
theorem tri_pred_le (k : Nat) :
    (k - 1) * (k - 1 + 1) / 2 ≤ k * (k + 1) / 2 := by
  have h : (k - 1) * (k - 1 + 1) ≤ k * (k + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `d` is at least the triangular number `T((r - 1) / 2)`. -/
theorem tri_le_of_sq_le (d r : Nat) (h : r * r ≤ 8 * d + 1) :
    (r - 1) / 2 * ((r - 1) / 2 + 1) / 2 ≤ d := by
  generalize hk : (r - 1) / 2 = k
  cases Nat.eq_zero_or_pos k with
  | inl zero => simp [zero]
  | inr pos =>
    have hr : 2 * k + 1 ≤ r := by omega
    have hm := Nat.mul_le_mul hr hr
    have e : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by grind
    omega
--- END: AI Generated ---

def Seed.smallestStep (seed : Seed) (h : seed.offset = 0) (n : Nat) : { t : Nat // (step seed h t).size >= n ∧ ((t = 0) ∨ ¬(step seed h (t - 1)).size > n)} := by
  constructor
  case val => exact smallestStepCalc n seed.base
  case property => constructor
                   case left => fun_cases smallestStepCalc
                                case case1 h1 =>
                                  rw [step_size_n_eq_base_plus_triangle_n]
                                  rw [triangle]
                                  rw [h1]
                                  simp
                                case case2 _ h2 =>
                                  rw [step_size_n_eq_base_plus_triangle_n]
                                  rw [triangle]
                                  exact h2
                                case case3 h1 h2 h3 root h6 =>
                                  intros
                                  rw [step_size_n_eq_base_plus_triangle_n]
                                  rw [triangle]
                                  simp +arith
                                  --- START: AI Generated ---
                                  have key := tri_of_sq (n - seed.base) root h6
                                  rw [key]
                                  omega
                                  --- END: AI Generated ---
                                case case4 h1 h2 h3 root h6 =>
                                  intros
                                  rw [step_size_n_eq_base_plus_triangle_n]
                                  rw [triangle]
                                  simp +arith
                                  --- START: AI Generated ---
                                  have hs : h3 < (root + 1) * (root + 1) := Nat.lt_succ_sqrt h3
                                  have key := tri_of_lt (n - seed.base) root hs
                                  omega
                                  --- END: AI Generated ---
                   case right => fun_cases smallestStepCalc
                                 case case1 h1 =>
                                   rw [step_size_n_eq_base_plus_triangle_n]
                                   rw [triangle]
                                   rw [h1]
                                   simp
                                 case case2 _ h2 =>
                                   rw [step_size_n_eq_base_plus_triangle_n]
                                   rw [triangle]
                                   simp
                                 case case3 h1 h2 h3 root h6 =>
                                   intros
                                   rw [step_size_n_eq_base_plus_triangle_n]
                                   rw [triangle]
                                   simp +arith
                                   --- START: AI Generated ---
                                   have key := tri_of_sq (n - seed.base) root h6
                                   have hle := tri_pred_le ((root - 1) / 2)
                                   rw [key] at hle
                                   omega
                                   --- END: AI Generated ---
                                 case case4 h1 h2 h3 root h6 =>
                                   intros
                                   rw [step_size_n_eq_base_plus_triangle_n]
                                   rw [triangle]
                                   simp +arith
                                   --- START: AI Generated ---
                                   have hs : h3 < (root + 1) * (root + 1) := Nat.lt_succ_sqrt h3
                                   have key := tri_of_lt (n - seed.base) root hs
                                   have hlo : root * root ≤ h3 := Nat.sqrt_le h3
                                   have hle := tri_le_of_sq_le (n - seed.base) root hlo
                                   omega
                                   --- END: AI Generated ---

def Seed.extendToLength (seed : Seed) (h : seed.offset = 0) (n : Nat) : Seed :=
  step seed h (smallestStep seed h n)

def Config.password (c : Config): String :=
  Id.run do
    let seed := c.seed.extendToLength c.seedWithZeroOffset (c.start + c.length + 1)
    let passwordChars := seed.key.extract (c.start - 1) (c.start - 1 + c.length)
    return .ofList passwordChars.toList

def solve (config : Config) : String :=
  config.password

def main : IO Unit := do
  let input <- IO.FS.readFile "../inputs/day8.txt"
  let config := parseConfig input
  println! s!"Day 08 - Part 2: {solve config}"
