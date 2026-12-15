module

public import Record.Schur.CoreDebt

@[expose] public section

/-! Generalize the rational-mesh separator to any number of odd colours. -/
noncomputable section
namespace Bonsai.Alphabet
open Polynomial JT HookProduct

theorem Nonneg.dilate {p : Pol} (h : Nonneg p) (a : ℚ) (ha : 0 ≤ a) :
    Nonneg (p.comp (C a*X)) := by
  have eq : p.comp (C a*X) =
      ∑ i ∈ Finset.range (p.natDegree+1), C (p.coeff i * a^i)*X^i := by
    conv => lhs; arg 1; rw [p.as_sum_range_C_mul_X_pow]
    rw [sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comp,C_comp,pow_comp,X_comp,mul_pow,map_mul,map_pow,mul_assoc]
  rw [eq]
  apply pos_sum
  intro i _
  apply Nonneg.scale _ (mul_nonneg (h i) (pow_nonneg ha i))
  intro k; rw [coeff_X_pow];split <;> norm_num

theorem big_eval (d : ℕ) {h : ℕ} (F : Forest h) : 0 < eval (((d:ℚ)+1)*5) (spec d (record F)) := by
  rw [spec_eval]
  apply power_strict
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have b : (((d:ℚ)+1)*5)^1 ≤ (((d:ℚ)+1)*5)^(i+1) := pow_le_pow_right₀ (by linarith) (by omega)
  have z : (-1:ℚ) ≤ (-1)^i := by
    rcases Nat.even_or_odd i with e|e
    · rw [e.neg_one_pow];norm_num
    · rw [e.neg_one_pow]
  rw [pow_one] at b
  simp only [colour,eval_add,eval_pow,eval_X,eval_mul,eval_neg,eval_one,eval_natCast]
  linarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℚ) d)]

theorem any_negative {h : ℕ} (d : ℕ) {F : Forest h} (neg : eval 0 (spec d (record F)) < 0)
    (G : Forest h) : ¬ SchurPositive (F+G) := by
  intro ok
  let a := (d:ℚ)+1
  have pos (A : Forest h) : 0 < eval 5 ((spec d (record A)).comp (C a*X)) := by
    rw [eval_comp,eval_mul,eval_C,eval_X];exact big_eval d A
  have hn : eval 0 ((spec d (record F)).comp (C a*X)) < 0 := by
    rw [eval_comp,eval_mul,eval_X,mul_zero];exact neg
  have h := (record_nonneg d ok).dilate a (by unfold a;positivity)
  rw [spec_product,mul_comp] at h
  exact crosses hn (pos F) (pos G) h
end Bonsai.Alphabet
