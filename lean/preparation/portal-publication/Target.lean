import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Nth

noncomputable def huberPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

noncomputable def huberCount (k : ℕ) : ℕ :=
  let p := huberPrime k
  ((List.range p).filter (fun q =>
    decide (q.Prime ∧ 4 ∣ p + q ∧ ((p + q) / 4).Prime))).length

def huberFirst (n : ℕ) (z : ℤ) : Prop :=
  (∃ k : ℕ, 1 ≤ k ∧ z = (k : ℤ) ∧ huberCount k = n ∧
    ∀ j : ℕ, 1 ≤ j → j < k → huberCount j ≠ n) ∨
  (z = -1 ∧ ∀ k : ℕ, 1 ≤ k → huberCount k ≠ n)

def huberFirstTable : List ℤ :=
  [1,3,7,21,37,50,52,78,96,115,129,144,167,174,222,237,252,268,271,280,
   273,354,421,420,419,466,463,505,528,546,615,545,663,620,636,656,640,
   659,747,752,738,741,892,879,889,916,938,949,915,1039,1063,1087,1076,1044]

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, n < 54 → ∃ z : ℤ, huberFirstTable[n]? = some z ∧ huberFirst n z
