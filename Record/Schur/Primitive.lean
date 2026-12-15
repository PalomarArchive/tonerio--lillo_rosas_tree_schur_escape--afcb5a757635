module

public import Record.Schur.Gaunt

@[expose] public section

/-! Formal integration on [0,1]. `J p` is the primitive with value 0 at 1;
`raise p = X * p + J p` is the signed-threshold operation at a new root. -/
noncomputable section
open Polynomial
namespace Bonsai.Harmonic

theorem primitive_exists (p : P) : ∃ q : P, derivative q = p ∧ q.eval 1 = 0 := by
  have aux : ∃ q : P, derivative q = p := by
    induction p using Polynomial.induction_on' with
    | add p q il ir =>
      obtain ⟨p',hp⟩ := il
      obtain ⟨q',hq⟩ := ir
      exact ⟨p'+q',by rw [derivative_add,hp,hq]⟩
    | monomial n a =>
      refine ⟨monomial (n+1) (a/(n+1)),?_⟩
      rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨q,hq⟩ := aux
  exact ⟨q-C (q.eval 1),by simp [hq],by simp⟩

def J (p : P) : P := (primitive_exists p).choose
def mean (p : P) : ℚ := -eval 0 (J p)
def raiseP (p : P) : P := X*p + J p

@[simp] theorem dJ (p : P) : derivative (J p) = p := (primitive_exists p).choose_spec.1
@[simp] theorem endJ (p : P) : eval 1 (J p) = 0 := (primitive_exists p).choose_spec.2

theorem unique {p q : P} (d : derivative p = derivative q) (e : eval 1 p = eval 1 q) :
    p = q := by
  have h : (p-q).natDegree = 0 := derivative_eq_zero.mp (by rw [derivative_sub,d,sub_self])
  have he : eval 1 (p-q) = 0 := by rw [eval_sub,e,sub_self]
  apply sub_eq_zero.mp
  rw [eq_C_of_natDegree_eq_zero h] at he ⊢
  simpa using congrArg (C : ℚ →+* P) he

@[simp] theorem J_zero : J 0 = 0 := unique (by simp) (by simp)
@[simp] theorem J_one : J 1 = X-1 := unique (by simp) (by simp)
@[simp] theorem J_add (p q : P) : J (p+q) = J p + J q := unique (by simp) (by simp)
@[simp] theorem J_C (r : ℚ) (p : P) : J (C r*p) = C r*J p :=
  unique (by simp) (by simp)
@[simp] theorem J_deriv (p : P) : J (derivative p) = p-C (p.eval 1) :=
  unique (by simp) (by simp)

@[simp] theorem mean_zero : mean 0 = 0 := by simp [mean]
@[simp] theorem mean_one : mean 1 = 1 := by simp [mean]
@[simp] theorem mean_add (p q : P) : mean (p+q) = mean p + mean q := by
  simp [mean,add_comm]
@[simp] theorem mean_C (r : ℚ) (p : P) : mean (C r*p) = r * mean p := by simp [mean]
@[simp] theorem mean_deriv (p : P) : mean (derivative p) = p.eval 1 - p.eval 0 := by simp [mean]
@[simp] theorem mean_D (p : P) : mean (D p) = 0 := by rw [D,mean_deriv]; simp [A]
@[simp] theorem mean_nat (n : ℕ) (p : P) : mean (n*p) = n*mean p := by
  simpa using mean_C (n:ℚ) p
@[simp] theorem mean_sub (p q : P) : mean (p-q) = mean p - mean q := by
  have h := mean_add (p-q) q
  rw [sub_add_cancel] at h
  linarith

@[simp] theorem mean_Q_succ (n : ℕ) : mean (Q (n+1)) = 0 := by
  have h := mean_D (Q (n+1))
  rw [eigen,← Nat.cast_succ, mul_assoc,mean_nat,mean_nat] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))).resolve_left (by positivity)

theorem Pos.nonneg {p : P} (hp : Pos p) : 0 ≤ mean p := by
  obtain ⟨n,h⟩ := hp
  induction h with
  | zero => simp
  | basis k _ => cases k <;> simp
  | add _ _ il ir => rw [mean_add]; exact add_nonneg il ir
  | scale r hr _ ih => rw [mean_C]; exact mul_nonneg hr ih

theorem Has.strict {p : P} (hp : Has 0 p) : 0 < mean p := by
  obtain ⟨c,q,hc,hq,rfl⟩ := hp
  rw [mean_add,mean_C,Q_zero,mean_one,mul_one]
  exact add_pos_of_pos_of_nonneg hc hq.nonneg

theorem Pos.of_strict {p : P} (hp : Pos p) : 0 < mean p → Has 0 p := by
  obtain ⟨n,h⟩ := hp
  induction h with
  | zero => simp
  | basis k _ =>
    cases k with
    | zero => exact fun _ => has_Q 0
    | succ => simp
  | @add p q l r il ir =>
    intro h
    rw [mean_add] at h
    by_cases e : 0 < mean p
    · exact (il e).add ⟨n,r⟩
    · rw [add_comm]; exact (ir (by linarith)).add ⟨n,l⟩
  | scale r hr h ih =>
    rw [mean_C]
    intro t
    have hr' : 0 < r := by
      by_contra! hn
      simp [le_antisymm hn hr] at t
    exact (ih ((mul_pos_iff_of_pos_left hr').mp t)).scale hr'

theorem pair22_0 : Has 0 (Q 2 * Q 2) := by
  apply ((pos_Q 2).mul (pos_Q 2)).of_strict
  have h := congrArg mean (pair_lower 1 1)
  norm_num at h
  have e (p : P) : mean (20*p) = 20*mean p := by simpa using mean_nat 20 p
  have f (p : P) : mean (12*p) = 12*mean p := by simpa using mean_nat 12 p
  rw [e,f] at h
  have pos := pair11_0.strict
  rw [Q_one] at pos
  linarith

theorem odd_mean {n : ℕ} (h : Odd n) : mean (Y^n) = 0 := by
  have e := mean_deriv (Y^(n+1))
  rw [derivative_pow,Nat.add_sub_cancel,dY,mul_right_comm,← map_ofNat (C : ℚ →+* P) (n := 2),
    ← map_mul,mean_C] at e
  have hy : eval 1 Y = 1 := by norm_num [Y]
  have hz : eval 0 Y = -1 := by norm_num [Y]
  rw [eval_pow,eval_pow,hy,hz,one_pow,pow_succ (-1:ℚ),h.neg_one_pow] at e
  norm_num at e
  exact e.resolve_left (by positivity)

theorem mean_raise (p : P) : mean (raiseP p) = 0 := by
  rw [show raiseP p = derivative (X*J p) by simp [derivative_mul,raiseP,add_comm]]
  rw [mean_deriv]
  simp

theorem raise_one : raiseP 1 = Q 1 := by simp [raiseP,Y]; ring
@[simp] theorem raise_zero : raiseP 0 = 0 := by simp [raiseP]
@[simp] theorem raise_add (p q : P) : raiseP (p+q) = raiseP p + raiseP q := by
  simp only [raiseP,J_add]; ring
@[simp] theorem raise_C (r : ℚ) (p : P) : raiseP (C r*p) = C r*raiseP p := by
  simp only [raiseP,J_C]; ring

theorem J_eigen (n : ℕ) : ((n:P)+1)*(n+2)*J (Q (n+1)) = A*derivative (Q (n+1)) := by
  apply unique
  · rw [derivative_mul]
    change _ = D (Q (n+1))
    rw [eigen,dJ]
    simp only [derivative_mul,derivative_add,derivative_natCast,derivative_one,
      derivative_ofNat,Nat.cast_succ]; ring
  · simp [A]

theorem raise_expansion (n : ℕ) :
    (2*(2*(n:P)+3))*raiseP (Q (n+1)) =
      (2*(n:P)+3)*Q (n+1) + ((n:P)+3)*Q (n+2) + (n:P)*Q n := by
  have l := lower_Q n
  have r := raise_Q (n+1)
  push_cast at r
  have e := J_eigen n
  have y : Y = 2*X-1 := rfl
  have d : (n:P)+2 ≠ 0 := by
    simpa only [map_add,map_natCast,map_ofNat] using
      (C_ne_zero.mpr (show (n:ℚ)+2 ≠ 0 by positivity))
  apply mul_left_cancel₀ d
  apply cancel_nat n
  unfold raiseP
  rw [y] at l r
  linear_combination 2*(2*(n:P)+3)*e - (n+2:P)*n * l - ((n:P)+1)*((n:P)+3) * r

variable {k : ℕ} {p : P}

theorem Pos.unscale {c : ℚ} (hp : Pos (C c*p)) (hc : 0 < c) : Pos p := by
  have hh := hp.scale (inv_pos.mpr hc).le
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hc.ne',map_one,one_mul] at hh

theorem Has.unscale {c : ℚ} (hp : Has k (C c*p)) (hc : 0 < c) : Has k p := by
  have hh := hp.scale (inv_pos.mpr hc)
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hc.ne',map_one,one_mul] at hh

theorem normalized_raise (n : ℕ) :
    C (2*(2*(n:ℚ)+3))*raiseP (Q (n+1)) =
      C (2*(n:ℚ)+3)*Q (n+1) + C ((n:ℚ)+3)*Q (n+2) + C (n:ℚ)*Q n := by
  simp only [map_mul,map_natCast,map_add,map_ofNat,raise_expansion]

theorem raise_pos {p : P} (h : Pos p) : Pos (raiseP p) := by
  obtain ⟨n,h⟩ := h
  induction h with
  | zero => rw [raise_zero]; exact pos_zero
  | add _ _ il ir => rw [raise_add]; exact il.add ir
  | scale r hr _ ih => rw [raise_C]; exact ih.scale hr
  | basis k _ =>
    cases k with
    | zero => rw [Q_zero, raise_one]; exact pos_Q 1
    | succ k =>
      apply Pos.unscale (c := 2*(2*(k:ℚ)+3)) _ (by positivity)
      rw [normalized_raise]
      exact (((pos_Q _).scale (by positivity)).add ((pos_Q _).scale (by positivity))).add
        ((pos_Q _).scale (by positivity))

theorem raise_Q1 : Has 1 (raiseP (Q 1)) ∧ Has 2 (raiseP (Q 1)) := by
  have e := normalized_raise 0
  constructor
  · apply Has.unscale (c := 2*(2*((0:ℕ):ℚ)+3)) _ (by norm_num)
    rw [e]
    exact (((has_Q _).scale (by norm_num)).add ((pos_Q _).scale (by norm_num))).add
      ((pos_Q _).scale (by norm_num))
  · apply Has.unscale (c := 2*(2*((0:ℕ):ℚ)+3)) _ (by norm_num)
    rw [e, add_comm (C _ * Q (0+1))]
    exact (((has_Q _).scale (by norm_num)).add ((pos_Q _).scale (by norm_num))).add
      ((pos_Q _).scale (by norm_num))

theorem raise_Q2 : Has 1 (raiseP (Q 2)) ∧ Has 2 (raiseP (Q 2)) := by
  have e := normalized_raise 1
  constructor
  · apply Has.unscale (c := 2*(2*((1:ℕ):ℚ)+3)) _ (by norm_num)
    rw [e,add_comm]
    exact ((has_Q _).scale (by norm_num)).add
      (((pos_Q _).scale (by norm_num)).add ((pos_Q _).scale (by norm_num)))
  · apply Has.unscale (c := 2*(2*((1:ℕ):ℚ)+3)) _ (by norm_num)
    rw [e]
    exact (((has_Q _).scale (by norm_num)).add ((pos_Q _).scale (by norm_num))).add
      ((pos_Q _).scale (by norm_num))

theorem Has.lift_raise {j : ℕ} (h : Has j p) (hr : Has k (raiseP (Q j))) : Has k (raiseP p) := by
  obtain ⟨c,q,hc,hq,rfl⟩ := h
  rw [raise_add,raise_C]
  exact (hr.scale hc).add (raise_pos hq)
end Bonsai.Harmonic
