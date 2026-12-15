module

public import Record.Schur.TwigBlocker

@[expose] public section

/-! Evaluation of the balanced core via its record polynomial. No assumed Rodrigues formula or asymptotic character estimates. -/
noncomputable section
namespace Bonsai.Balanced
open Harmonic Twig Polynomial Stem JT Alphabet

/-- The unbalanced-degree Jacobi operator for a path in d odd colours. -/
def residual (d n : ℕ) (p : P) : P :=
  A*derivative (derivative p) + (Y+((d:P)-(n:P))*(X-1))*derivative p - (n:P)*((d:P)+1)*p

theorem dL (d : ℕ) (p : P) : derivative (L d p) = ((d:P)+1)*p+X*derivative p := by
  simp only [L,derivative_mul,derivative_add,derivative_X,derivative_natCast,dJ];ring

set_option maxHeartbeats 800000 in
theorem residual_step (d n : ℕ) (p : P) : derivative (residual d (n+1) (L d p)) =
    X * derivative (residual d n p) + ((d:P)+2)*residual d n p := by
  simp only [residual,dL,derivative_add,derivative_sub,derivative_mul,dA,dY,derivative_X,
    derivative_natCast,derivative_one,derivative_zero,Nat.cast_succ]
  unfold A Y; ring

theorem residual_end (d n : ℕ) (p : P) :
    eval 1 (residual d (n+1) (L d p)) = eval 1 (residual d n p) := by
  simp only [residual,dL,A,Y,eval_add,eval_sub,eval_mul,eval_X,eval_one,eval_ofNat,
    eval_natCast,Nat.cast_succ]
  have ee : eval 1 (L d p) = eval 1 p := by simp [L]
  rw [ee];ring

theorem path_residual {h n : ℕ} {F : Forest h} (d : ℕ) (b : Bare F n) :
    residual d n (profile d F) = 0 := by
  induction b with
  | empty => simp [residual]
  | @next h F n p ih =>
    rw [graft]
    apply Harmonic.unique
    · rw [residual_step,ih];simp
    · rw [residual_end,ih]

theorem balanced {h d : ℕ} {F : Forest h} (b : Bare F d) : profile d F = Q d := by
  have e := path_residual d b
  rw [residual,sub_self,zero_mul,add_zero,add_comm (A*_)] at e
  have hd : D (profile d F) = (d:P)*(d+1)*profile d F := by
    rw [D_eq]; exact sub_eq_zero.mp e
  rw [eigen_unique _ d hd,at_one,map_one,one_mul]

theorem balanced_next (d : ℕ) : 2*L d (Q d) = Q d + Q (d+1) := by
  cases d with
  | zero => simp [L,Y]
  | succ n =>
    apply cancel_nat (n+1)
    have h := raise_Q (n+1)
    unfold Y at h
    unfold L
    push_cast at h ⊢
    linear_combination 2*J_eigen n - h

theorem adjoint (p q : P) : mean (D p*q) = mean (p*D q) := by
  have e := mean_deriv (A*derivative p*q - p*(A*derivative q))
  have dr : derivative (A*derivative p*q - p*(A*derivative q)) = D p*q - p*D q := by
    simp only [D,derivative_sub,derivative_mul];ring
  rw [dr,mean_sub] at e
  apply sub_eq_zero.mp
  rw [e];simp [A]

theorem mean_coeff (a b : ℕ) (p : P) : mean ((a:P)*(b+1)*p) = (a:ℚ)*(b+1)*mean p := by
  rw [mul_assoc,mean_nat,← Nat.cast_succ,mean_nat,Nat.cast_succ,mul_assoc]

theorem orth {a b : ℕ} (lt : a < b) : mean (Q a * Q b) = 0 := by
  have e := adjoint (Q a) (Q b)
  rw [eigen,eigen,mul_assoc _ (Q a),mul_left_comm (Q a),mean_coeff,mean_coeff] at e
  have l : (a:ℚ) < b := by exact_mod_cast lt
  have ne : (a:ℚ)*(a+1) ≠ (b:ℚ)*(b+1) := by
    apply ne_of_lt; nlinarith
  exact (mul_eq_mul_right_iff.mp e).resolve_left ne

theorem three_term (n : ℕ) : (2*(n:P)+1)*(Y*Q n) = ((n:P)+1)*Q (n+1)+(n:P)*Q (n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one]
    have e := raise_Q (n+1)
    push_cast at e ⊢
    linear_combination -(lower_Q n) - e

theorem timesY (n : ℕ) (p : P) : (2*(n:ℚ)+1)*mean (Y*Q n*p) =
    ((n:ℚ)+1)*mean (Q (n+1)*p) + (n:ℚ)*mean (Q (n-1)*p) := by
  have e := congrArg mean (congrArg (· * p) (three_term n))
  have g (a : ℚ) (f q : P) : mean (C a * f * q) = a * mean (f*q) := by rw [mul_assoc,mean_C]
  have h (m : ℕ) : C (m:ℚ) = (m:P) := by simp
  rw [show (2*(n:P)+1) = C (2*(n:ℚ)+1) by simp only [map_add,map_mul,h,map_one,map_ofNat],
      show ((n:P)+1) = C ((n:ℚ)+1) by simp,add_mul ((C ((n:ℚ)+1))*_) _ p,g,mean_add,g,
      mul_assoc (n:P),mean_nat] at e
  exact e

theorem same_orth (n : ℕ) : mean (Y*Q n*Q n) = 0 := by
  have e := timesY n (Q n)
  rw [mul_comm (Q (n+1)),orth (by omega)] at e
  have h : (n:ℚ)*mean (Q (n-1)*Q n) = 0 := by
    cases n with
    | zero => simp
    | succ n => rw [orth (by omega),mul_zero]
  rw [h,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem norm_Q (n : ℕ) : (2*(n:ℚ)+1)*mean (Q n*Q n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := timesY n (Q (n+1))
    have f := timesY (n+1) (Q n)
    rw [orth (by omega : n-1 < n+1),mul_zero,add_zero] at e
    rw [mul_comm (Q (n+1+1)),orth (by omega),mul_zero,zero_add,Nat.add_sub_cancel,
      mul_right_comm, Nat.cast_add,Nat.cast_one] at f
    push_cast
    apply mul_left_cancel₀ (show (n:ℚ)+1 ≠ 0 by positivity)
    linear_combination -(2*((n:ℚ)+1)+1)*e + (2*(n:ℚ)+1)*f + ((n:ℚ)+1)*ih

theorem cross_Q (n : ℕ) :
    (2*(n:ℚ)+1)*(2*n+3)*mean (Y*Q n*Q (n+1)) = n+1 := by
  have e := timesY n (Q (n+1))
  rw [orth (by omega : n-1 < n+1),mul_zero,add_zero] at e
  have f := norm_Q (n+1)
  push_cast at f
  linear_combination (2*(n:ℚ)+3)*e+((n:ℚ)+1)*f
end Bonsai.Balanced
