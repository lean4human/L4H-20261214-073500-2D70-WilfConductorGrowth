import Mathlib

def wishpool_target_prop : Prop := (
let f : ℕ → ℕ := fun n =>
  Set.ncard {S : AddSubmonoid ℕ |
    IsLeast {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S} n}
∃ A B : ℝ, 0 < A ∧ 0 < B ∧
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    A * (Real.sqrt 2) ^ n ≤ (f n : ℝ) ∧
      (f n : ℝ) ≤ B * (Real.sqrt 2) ^ n
)
