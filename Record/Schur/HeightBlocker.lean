module

public import Record.Schur.EscapeBlocker

@[expose] public section

/-! The obstruction is independent of height padding and applies to a
partner of arbitrary order, height and sign profile. -/
noncomputable section
namespace Bonsai.Alphabet
open Polynomial Literal

theorem raw_lift {h : ℕ} (d : ℕ) (F : Forest h) : raw d (liftHeight F) = raw d F := by
  apply Polynomial.funext
  intro x
  rw [raw_eval,raw_eval,lift_size,powerSum,powerSum,lift_law]

theorem raw_widen {h : ℕ} (d : ℕ) (F : Forest h) (k : ℕ) : raw d (widen F k) = raw d F := by
  induction k with
  | zero => rfl
  | succ k ih => rw [widen,raw_lift,ih]

theorem forest_blockers (k : ℕ) (G : Forest (6+k)) :
    ¬SchurPositive (widen T25 k+G) ∧ ¬SchurPositive (widen T27 k+G) := by
  constructor
  · apply separated_blocker _ G;rw [raw_widen];exact separated25
  · apply separated_blocker _ G;rw [raw_widen];exact separated27

theorem vertex_blocker {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop}
    (k : ℕ) (G : Forest (6+k)) (M : Realizes a Finset.univ (widen T25 k+G)) : ¬ JT.Positive a :=
  fun p => (forest_blockers k G).1 ((JT.literal_iff M).mp p)
end Bonsai.Alphabet
