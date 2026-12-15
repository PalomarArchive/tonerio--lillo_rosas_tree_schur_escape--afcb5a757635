module

public import Record.Schur.HeightBlocker
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

/-! A negative odd-alphabet specialization rules out *every* forest partner,
even if the partner is itself negative there. We give an elementary rational
mesh proof, requiring no analytic IVT or numerical root approximation. -/
noncomputable section
namespace Bonsai.Alphabet
open Polynomial JT Finset

def Interval (x : ℚ) := 0 ≤ x ∧ x ≤ 5

def Controlled (p : Pol) : Prop := ∃ K : ℚ, 0 < K ∧
  (∀ x, Interval x → |eval x p| ≤ K) ∧
  (∀ x y, Interval x → Interval y → |eval x p-eval y p| ≤ K*|x-y|)

theorem Controlled.add {p q : Pol} (hp : Controlled p) (hq : Controlled q) : Controlled (p+q) := by
  obtain ⟨A,ha,ba,ea⟩ := hp
  obtain ⟨B,hb,bb,eb⟩ := hq
  refine ⟨A+B,add_pos ha hb,fun x hx => ?_,fun x y hx hy => ?_⟩
  · rw [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (ba _ hx) (bb _ hx))
  · rw [eval_add,eval_add,show eval x p + eval x q - (eval y p + eval y q) =
      (eval x p-eval y p)+(eval x q-eval y q) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ea _ _ hx hy) (eb _ _ hx hy))

theorem Controlled.timesX {p : Pol} (hp : Controlled p) : Controlled (p*X) := by
  obtain ⟨A,ha,ba,ea⟩ := hp
  refine ⟨6*A,by positivity,fun x hx => ?_,fun x y hx hy => ?_⟩
  · rw [eval_mul,eval_X,abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_mul (ba _ hx) hx.2 hx.1 ha.le).trans (by linarith)
  · rw [eval_mul,eval_X,eval_mul,eval_X,
      show eval x p*x-eval y p*y = eval x p*(x-y)+(eval x p-eval y p)*y by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hy.1]
    exact (add_le_add (mul_le_mul_of_nonneg_right (ba _ hx) (abs_nonneg _))
      (mul_le_mul (ea _ _ hx hy) hy.2 hy.1 (by positivity))).trans (by apply le_of_eq;ring)

theorem controlled (p : Pol) : Controlled p := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨|a|+1,by positivity,fun x _ => ?_,fun x y _ _ => ?_⟩
    · rw [eval_C];linarith
    · rw [eval_C,eval_C,sub_self,abs_zero];positivity
  | add _ _ l r => exact l.add r
  | monomial n a ih => rw [pow_succ,← mul_assoc];exact ih.timesX

theorem uniform_floor {p : Pol} (hp : Nonneg p) (h5 : 0 < eval 5 p) {a : ℚ} (ha : 0 < a) :
    ∃ d : ℚ, 0 < d ∧ ∀ x, a ≤ x → d ≤ eval x p := by
  obtain ⟨j,hj⟩ := positive_some_coeff (by norm_num) h5
  have h : j < p.natDegree+1 := by
    by_contra! he
    exact hj.ne' (coeff_eq_zero_of_natDegree_lt (by omega))
  refine ⟨p.coeff j * a^j,by positivity,?_⟩
  intro x hx
  have h0 := ha.le.trans hx
  rw [eval_eq_sum_range]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hx j) hj.le)
  exact single_le_sum (fun i _ => mul_nonneg (hp _) (pow_nonneg h0 _)) (mem_range.mpr h)

theorem initial_point {p : Pol} (neg : eval 0 p < 0) : ∃ a, 0 < a ∧ a ≤ 5 ∧ eval a p < 0 := by
  obtain ⟨K,hK,_,e⟩ := controlled p
  let a := min 1 ((-eval 0 p)/(2*K))
  have h1 : 0 < a := lt_min (by norm_num) (div_pos (neg_pos.mpr neg) (by positivity))
  have h2 : a ≤ 1 := min_le_left _ _
  have h3 := (le_div_iff₀ (show 0 < 2*K by positivity)).mp
    (show a ≤ (-eval 0 p)/(2*K) from min_le_right _ _)
  refine ⟨a,h1,by linarith,?_⟩
  have k := (le_abs_self _).trans (e a 0 ⟨h1.le,by linarith⟩ ⟨le_rfl,by norm_num⟩)
  rw [sub_zero,abs_of_pos h1] at k
  nlinarith

theorem crosses {p q : Pol} (neg : eval 0 p < 0) (hp : 0 < eval 5 p) (hq : 0 < eval 5 q) :
    ¬Nonneg (p*q) := by
  intro nn
  obtain ⟨a,ha,ha5,hpa⟩ := initial_point neg
  obtain ⟨d,hd,lo⟩ := uniform_floor nn (by rw [eval_mul]; exact mul_pos hp hq) ha
  obtain ⟨K,hK,_,e⟩ := controlled p
  obtain ⟨M,hM,b,_⟩ := controlled q
  obtain ⟨n,hn⟩ := exists_nat_gt (K*(5-a)*M/d)
  have hn' : (0:ℚ) < n := lt_of_le_of_lt (div_nonneg
    (mul_nonneg (mul_nonneg hK.le (sub_nonneg.mpr ha5)) hM.le) hd.le) hn
  let step : ℚ := (5-a)/n
  let x := fun i : ℕ => a+i*step
  have hst : 0 ≤ step := div_nonneg (sub_nonneg.mpr ha5) hn'.le
  have small : K*step*M < d := by
    rw [div_lt_iff₀ hd] at hn
    unfold step
    rw [← mul_div_assoc,mul_comm (_ / _),← mul_div_assoc,div_lt_iff₀ hn']
    linarith
  have last : x n = 5 := by unfold x step;rw [mul_div_cancel₀ _ hn'.ne'];ring
  have bounds (i : ℕ) (hi : i ≤ n) : a ≤ x i ∧ Interval (x i) := by
    have a1 : a ≤ x i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hst)
    refine ⟨a1,ha.le.trans a1,?_⟩
    rw [← last]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hst)
  have stay (i : ℕ) (hi : i ≤ n) : eval (x i) p < 0 := by
    induction i with
    | zero => simpa [x] using hpa
    | succ i ih =>
      obtain ⟨ay,hy⟩ := bounds (i+1) hi
      have hx := (bounds i (by omega)).2
      specialize ih (by omega)
      have v := e (x (i+1)) (x i) hy hx
      rw [show x (i+1)-x i = step by unfold x;push_cast;ring,abs_of_nonneg hst] at v
      by_contra! nonneg
      have h : |eval (x (i+1)) p| ≤ K*step := by
        rw [abs_of_nonneg nonneg];linarith [(le_abs_self _).trans v]
      have hh := (lo _ ay).trans (le_abs_self _)
      rw [eval_mul,abs_mul] at hh
      exact small.not_ge (hh.trans (mul_le_mul h (b _ hy) (abs_nonneg _) (mul_nonneg hK.le hst)))
  have lastNeg := stay n le_rfl
  rw [last] at lastNeg
  exact hp.not_ge lastNeg.le

theorem negative_blocker {h : ℕ} {F : Forest h} (neg : eval 0 (spec 4 (record F)) < 0)
    (G : Forest h) : ¬ SchurPositive (F+G) := by
  intro ok
  have h0 := record_nonneg 4 ok
  rw [spec_product] at h0
  exact crosses neg (spec_five_pos F) (spec_five_pos G) h0
end Bonsai.Alphabet
