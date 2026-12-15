module

public import Record.Schur.OddBlocker

@[expose] public section

/-! Propagation of a strictly negative equal-column specialization through
large *connected* root-leaf padding. The argument is an effective rational
polynomial estimate, with no limiting characters as hypotheses. -/
noncomputable section
namespace Bonsai.Balanced
open Polynomial Harmonic Twig JT Alphabet

def z (d : ℕ) : P := (d:P) - ((d:P)+1)*X

def mass (d : ℕ) (p : P) (l : ℕ) : ℚ := mean (z d^l*p)

variable (d : ℕ)

theorem parts (p : P) (l : ℕ) :
    ((d:ℚ)+1)*((l:ℚ)+1)*mass d p l =
      (d:ℚ)^(l+1)*eval 0 p - (-1:ℚ)^(l+1)*eval 1 p + mass d (derivative p) (l+1) := by
  have e := mean_deriv (z d^(l+1)*p)
  have h : derivative (z d) = -((d:P)+1) := by simp [z,derivative_mul]
  have de : derivative (z d^(l+1)*p) = C (-(((d:ℚ)+1)*(l+1))) * (z d^l*p) +
      z d^(l+1)*derivative p := by
    rw [derivative_mul,derivative_pow,h,Nat.add_sub_cancel]
    simp only [map_neg,map_mul,map_add,map_one,map_natCast,Nat.cast_succ];ring
  have ez : eval 0 (z d) = d := by simp [z]
  have eo : eval 1 (z d) = -1 := by simp [z]
  rw [de,mean_add,mean_C,eval_mul,eval_mul,eval_pow,eval_pow,ez,eo] at e
  unfold mass;linarith

theorem sign_abs (l : ℕ) : |(-1:ℚ)^l| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]

theorem mass_bound (hd : 2 ≤ d) (p : P) :
    ∃ K : ℚ, 0 < K ∧ ∀ l : ℕ, ((l:ℚ)+1)*|mass d p l| ≤ K*(d:ℚ)^(l+1) := by
  have h : (2:ℚ) ≤ d := by exact_mod_cast hd
  induction n : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind N ih =>
    have aux : ∃ K : ℚ, 0 < K ∧ ∀ l : ℕ,
        ((l:ℚ)+1)*|mass d (derivative p) l| ≤ K*(d:ℚ)^(l+1) := by
      by_cases t : p.natDegree=0
      · refine ⟨1,by norm_num,fun l => ?_⟩
        rw [derivative_eq_zero.mpr t,mass,mul_zero,mean_zero,abs_zero,mul_zero]
        positivity
      · exact ih _ ((natDegree_derivative_lt t).trans_eq n) _ rfl
    obtain ⟨K,hk,b⟩ := aux
    refine ⟨|eval 0 p|+|eval 1 p|+K*d,by positivity,fun l => ?_⟩
    have v : (1:ℚ) ≤ d := by linarith
    have y : (1:ℚ) ≤ (d:ℚ)^(l+1) := one_le_pow₀ v
    have q := b (l+1)
    have r : |mass d (derivative p) (l+1)| ≤ K*(d:ℚ)^(l+1+1) :=
      (le_mul_of_one_le_left (abs_nonneg _) (show (1:ℚ) ≤ (↑(l+1:ℕ):ℚ)+1 by push_cast;linarith)).trans q
    apply le_trans (le_mul_of_one_le_left (mul_nonneg (by positivity) (abs_nonneg _))
      (show (1:ℚ) ≤ (d:ℚ)+1 by linarith))
    rw [← mul_assoc,← abs_of_pos (show 0 < ((d:ℚ)+1)*((l:ℚ)+1) by positivity),← abs_mul,parts]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_sub _ _) r)
    rw [abs_mul,abs_mul,sign_abs,abs_of_nonneg (show (0:ℚ) ≤ (d:ℚ)^(l+1) by positivity),
      one_mul,pow_succ (d:ℚ) (l+1)]
    linarith [mul_le_mul_of_nonneg_left y (abs_nonneg (eval 1 p))]

theorem eventual (hd : 2 ≤ d) (p : P) (neg : eval 0 p < 0) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, mass d p l < 0 := by
  obtain ⟨K,hk,b⟩ := mass_bound d hd (derivative p)
  obtain ⟨L,bound⟩ := exists_nat_gt ((|eval 1 p|+K*d)/(-eval 0 p))
  rw [div_lt_iff₀ (by linarith)] at bound
  refine ⟨L,?_⟩
  intro l hl
  have h : (2:ℚ) ≤ d := by exact_mod_cast hd
  have x : (L:ℚ) ≤ (l:ℚ) := by exact_mod_cast hl
  have q : ((l:ℚ)+1)*eval 0 p + |eval 1 p| + K*d < 0 := by nlinarith
  have growth : (l:ℚ)+1 ≤ (d:ℚ)^(l+1) := by
    have e : (l+1:ℕ) ≤ 2^l := Nat.lt_two_pow_self
    have p : (l:ℚ)+1 ≤ (2:ℚ)^l := by exact_mod_cast e
    exact p.trans ((pow_le_pow_left₀ (by norm_num) h l).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have k := b (l+1)
  rw [Nat.cast_succ,pow_succ (d:ℚ) (l+1)] at k
  have a : ((l:ℚ)+1)*mass d (derivative p) (l+1) ≤ K*((d:ℚ)^(l+1)*d) := by
    apply le_trans _ k
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (show (0:ℚ) ≤ (l:ℚ)+1 by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have c : ((l:ℚ)+1)*(-((-1:ℚ)^(l+1)*eval 1 p)) ≤ (d:ℚ)^(l+1)*|eval 1 p| := by
    have m := neg_le_abs ((-1:ℚ)^(l+1)*eval 1 p)
    rw [abs_mul,sign_abs,one_mul] at m
    exact (mul_le_mul_of_nonneg_left m (by positivity : (0:ℚ) ≤ (l:ℚ)+1)).trans
      (mul_le_mul_of_nonneg_right growth (abs_nonneg _))
  apply neg_of_mul_neg_right (a:=((d:ℚ)+1)*((l:ℚ)+1)) _ (by positivity)
  rw [parts]
  apply neg_of_mul_neg_right (a:=(l:ℚ)+1) _ (by positivity)
  linarith [mul_neg_of_pos_of_neg (show (0:ℚ) < (d:ℚ)^(l+1) by positivity) q]

variable {h : ℕ}

def signed (d : ℕ) (F : Forest h) : P := C ((-1:ℚ)^(size F)) * profile d F

theorem leaf_profile (i : ℕ) : profile d (leaf i) = -z d := by
  rw [leaf,graft,empty,L,J_one,z];ring

theorem scaled_profile (F : Forest h) (l : ℕ) : profile d (l • F) = profile d F ^ l := by
  induction l with
  | zero => simp
  | succ l ih => rw [succ_nsmul,disjoint,ih,pow_succ]

theorem root_padding (F : Forest (h+1)) (l : ℕ) :
    eval 0 (spec d (record (root (l • leaf h+F)))) = (d:ℚ) * mass d (signed d F) l := by
  rw [odd_eval,size_root,size_add (l • leaf h),size_smul,size_leaf,mul_one,graft,disjoint,
    scaled_profile,leaf_profile,L,eval_add,eval_mul,eval_X,zero_mul,zero_add,eval_mul,eval_natCast]
  have e : (-z d)^l = C ((-1:ℚ)^l) * z d^l := by
    rw [map_pow,map_neg,map_one,← mul_pow,neg_one_mul]
  rw [e,mul_assoc (C _),J_C,eval_mul,eval_C]
  rw [mass,signed,mul_left_comm _ (C _),mean_C,mean,pow_succ,pow_add]
  linear_combination -(d:ℚ)*(-1)^(size F) * eval 0 (J (z d^l * profile d F)) * sign_sq l

/-- Above any fixed strictly negative core, all sufficiently leaf-padded
trees are unmaskable. Both parities, any additional forest. -/
theorem debt_survives (hd : 2 ≤ d) (F : Forest (h+1))
    (neg : eval 0 (spec d (record F)) < 0) :
    ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ k : ℕ, ∀ G : Forest (h+2+k),
      ¬SchurPositive (widen (root (l • leaf h+F)) k + G) := by
  have n : eval 0 (signed d F) < 0 := by
    rw [signed,eval_mul,eval_C];rwa [odd_eval] at neg
  obtain ⟨L₀,e⟩ := eventual d hd _ n
  refine ⟨L₀,fun l hl k G => any_negative d ?_ G⟩
  clear G
  let T := root (l • leaf h+F)
  have sz : size (widen T k) = size T := by
    induction k with
    | zero => rfl
    | succ k ih => rw [widen,lift_size,ih]
  change eval 0 (spec d (record (widen T k))) < 0
  rw [spec_record,sz,raw_widen,← spec_record,root_padding]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast (by omega : 0 < d)) (e l hl)

theorem balanced_unmaskable (hd : 3 ≤ d) :
    ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ k : ℕ, ∀ G : Forest (d+3+k),
      ¬SchurPositive (widen (root (l • leaf (d+1)+Ctree d)) k + G) :=
  debt_survives d (by omega) (Ctree d) (core_negative d hd)
end Bonsai.Balanced
