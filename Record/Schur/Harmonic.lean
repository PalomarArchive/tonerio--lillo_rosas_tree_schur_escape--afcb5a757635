module

public import Record.Pruning
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-! A rational, factorial-free Legendre linearization argument. Work in ℚ[X];
no analytic regularity, quadrature, rounding or external Gaunt formula. -/
noncomputable section
open Polynomial
namespace Bonsai.Harmonic
abbrev P := Polynomial ℚ

def A : P := X * (X - 1)
def Y : P := 2 * X - 1
def D (p : P) : P := derivative (A * derivative p)

theorem dA : derivative A = Y := by simp [A,Y,derivative_mul]; ring
theorem dY : derivative Y = 2 := by simp [Y,derivative_mul]
theorem disc : Y^2 = 4*A + 1 := by unfold A Y; ring

theorem D_eq (p : P) : D p = Y * derivative p + A * derivative (derivative p) := by
  rw [D,derivative_mul,dA]
@[simp] theorem D_add (p q : P) : D (p+q) = D p + D q := by simp [D,mul_add]
@[simp] theorem D_sub (p q : P) : D (p-q) = D p - D q := by simp [D,mul_sub]
@[simp] theorem D_C (c : ℚ) (p : P) : D (C c*p) = C c*D p := by
  simp only [D,derivative_C_mul,mul_left_comm A (C c)]
theorem D_mul (p q : P) : D (p*q) = D p*q + p*D q + 2*A*derivative p*derivative q := by
  simp only [D_eq, derivative_mul, derivative_add]; ring

/-- Raising operator normalized at one. -/
def Q : ℕ → P
  | 0 => 1
  | n+1 => Y*Q n + C ((n+1:ℚ)⁻¹) * (2*A*derivative (Q n))

@[simp] theorem Q_zero : Q 0 = 1 := rfl
@[simp] theorem Q_one : Q 1 = Y := by rw [Q]; simp
@[simp] theorem Q_at_one (n : ℕ) : (Q n).eval 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Q]; simp [A,Y,ih]; norm_num

theorem cancel_nat (n : ℕ) {p q : P} (e : ((n:P)+1)*p = ((n:P)+1)*q) : p = q := by
  apply mul_left_cancel₀ _ e
  have h : (n:ℚ)+1 ≠ 0 := by positivity
  simpa using (show C ((n:ℚ)+1) ≠ (0:P) by exact C_ne_zero.mpr h)

theorem raise_Q (n : ℕ) : ((n:P)+1)*Q (n+1) = ((n:P)+1)*Y*Q n + 2*A*derivative (Q n) := by
  rw [Q,mul_add,← mul_assoc,← mul_assoc]
  have h : ((n:P)+1)*C ((n+1:ℚ)⁻¹) = 1 := by
    simpa using congrArg (C : ℚ →+* P) (mul_inv_cancel₀ (show (n:ℚ)+1 ≠ 0 by positivity))
  rw [h,one_mul]

theorem d_raise (n : ℕ) (h : D (Q n) = (n:P)*(n+1)*Q n) :
    derivative (Q (n+1)) = 2*(n+1:P)*Q n + Y*derivative (Q n) := by
  have e := congrArg derivative (raise_Q n)
  rw [mul_assoc 2 A,derivative_add,derivative_mul,derivative_mul,derivative_mul,
    derivative_mul, dY, derivative_add,derivative_natCast,derivative_one,
    derivative_ofNat] at e
  change _ = _ + (0 * _ + 2 * D (Q n)) at e
  rw [h] at e
  apply cancel_nat n
  linear_combination e

theorem eigen (n : ℕ) : D (Q n) = (n:P)*(n+1)*Q n := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    have r := d_raise n ih
    simp only [D_eq,r,derivative_add,derivative_mul,derivative_natCast,derivative_one,
      derivative_ofNat,dY,Nat.cast_succ]
    rw [D_eq] at ih
    linear_combination Y * ih - (n+2:P) * (raise_Q n)

theorem lower_Q (n : ℕ) : 2*A*derivative (Q (n+1)) =
    ((n:P)+1)*(Y*Q (n+1)-Q n) := by
  rw [d_raise n (eigen n)]
  linear_combination -Y * (raise_Q n) - ((n:P)+1)*Q n * disc

/-- Factoring the two adjacent Sturm–Liouville equations lowers both indices. -/
theorem pair_lower (a b : ℕ) :
    ((a:P)+b+2)*((a:P)+b+3)*(Q (a+1)*Q (b+1)) - D (Q (a+1)*Q (b+1)) =
      ((a:P)+b+2)*((a:P)+b+1)*(Q a*Q b) - D (Q a*Q b) := by
  have hA : 2*A ≠ 0 := by
    unfold A
    have h : (X:P) - 1 ≠ 0 := by
      intro h
      have he := congrArg (eval (0:ℚ)) h
      simp at he
    exact mul_ne_zero (by norm_num) (mul_ne_zero X_ne_zero h)
  have e (i j : ℕ) :
      2*A*(2*A*derivative (Q (i+1))*derivative (Q (j+1))) =
        ((i:P)+1)*(Y*Q (i+1)-Q i)*(((j:P)+1)*(Y*Q (j+1)-Q j)) := by
    rw [← lower_Q, ← lower_Q]; ring
  have f (i j : ℕ) : 2*A*(2*A*derivative (Q i)*derivative (Q j)) =
      (((i:P)+1)*Q (i+1)-((i:P)+1)*Y*Q i)*(((j:P)+1)*Q (j+1)-((j:P)+1)*Y*Q j) := by
    rw [raise_Q,raise_Q]; ring
  apply mul_left_cancel₀ hA
  simp only [D_mul,eigen,Nat.cast_succ]
  simp only [mul_sub (2*A),mul_add (2*A)]
  rw [e,f]
  linear_combination -((a:P)+1)*((b:P)+1)*(Q (a+1)*Q (b+1)-Q a*Q b)*disc

/-- Uniqueness of polynomial eigenvectors from the boundary value at x=1. -/
theorem ode_unique (p : P) (k : ℕ) (c : P) (dc : derivative c = 0)
    (h : A * derivative (derivative p) + ((k:P)+1)*Y*derivative p = c*p)
    (e : p.eval 1 = 0) : p = 0 := by
  induction d : p.natDegree using Nat.strong_induction_on generalizing p k c with
  | ind d ih =>
    by_cases z : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero z] at e ⊢
      simpa using congrArg (C : ℚ →+* P) e
    have e' := congrArg (eval (1:ℚ)) h
    simp [A,Y,e] at e'
    have ed : (derivative p).eval 1 = 0 := by
      have u : (k:ℚ)+1 ≠ 0 := by positivity
      norm_num [u] at e'
      exact e'
    have hd := congrArg derivative h
    simp only [derivative_add,derivative_mul,dA,dY,dc,derivative_natCast,derivative_one] at hd
    have d0 : derivative p = 0 := by
      refine ih _ ((natDegree_derivative_lt z).trans_eq d) (derivative p) (k+1)
        (c - 2*((k:P)+1)) ?_ ?_ ed rfl
      · simp [dc,derivative_mul]
      · push_cast
        linear_combination hd
    exact (z (derivative_eq_zero.mp d0)).elim

theorem eigen_unique (p : P) (n : ℕ) (e : D p = (n:P)*(n+1)*p) : p = C (p.eval 1)*Q n := by
  apply sub_eq_zero.mp
  apply ode_unique _ 0 ((n:P)*(n+1)) (by simp [derivative_mul])
  · have h : D (p-C (p.eval 1)*Q n) = (n:P)*(n+1)*(p-C (p.eval 1)*Q n) := by
      rw [D_sub,D_C,e,eigen]; ring
    rw [D_eq] at h
    simpa [add_comm] using h
  · simp
end Bonsai.Harmonic
