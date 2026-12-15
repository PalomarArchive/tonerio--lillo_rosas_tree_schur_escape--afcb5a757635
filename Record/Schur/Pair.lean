module

public import Record.Schur.JetMoments

@[expose] public section

/-! The complete binary rim: everything lives on the forest of grandchildren.
This is a derivative version of the binary leading-hook transfer. -/
noncomputable section
namespace Bonsai.Harmonic
open Polynomial Stem
variable {h : ℕ}

def zeta (t : ℕ) (F : Forest h) := phi t W F - phi t PW F

theorem by_parts (p : P) (h : p.eval 1 = 0) (t : ℕ) :
    mean (X^t*derivative (X*p)) = -(t:ℚ)*mean (X^t*p) := by
  have e := mean_deriv (X^(t+1)*p)
  have d : derivative (X^(t+1)*p) = (t:P)*(X^t*p)+X^t*derivative (X*p) := by
    rw [derivative_mul,derivative_X_pow_succ,derivative_mul]
    simp only [map_add,map_natCast,map_one,derivative_X,pow_succ];ring
  rw [d,mean_add,mean_nat] at e
  simp only [eval_mul,eval_pow,eval_X,one_pow,h,mul_zero,
    zero_pow (Nat.succ_ne_zero t),zero_mul,sub_zero] at e
  linarith

theorem collapse_marks (A B : Forest h) :
    PW (root A+root B) - derivative (X*PU (root A+root B)) + saved (root A+root B) =
      X^2 * PW (A+B) := by
  rw [PW_add,PU_add,saved_add,PW_add]
  simp only [W_root,U_root,PW_root,PU_root,saved_root,raiseP,derivative_mul,derivative_add,
    derivative_X,dJ,J_add];ring

theorem weighted_marks (t : ℕ) (A B : Forest h) :
    phi t PW (root A+root B) + t*phi t PU (root A+root B) + phi t saved (root A+root B) =
    phi (t+2) PW (A+B) := by
  unfold phi
  rw [pow_add,mul_assoc,← collapse_marks,mul_add,mul_sub,mean_add,mean_sub,
    by_parts _ (ends _).2.1];ring

theorem pair_elbow (t : ℕ) (A B : Forest h) (ht : 0 < t) :
    elbow t (root A+root B) = -zeta (t+2) (A+B) := by
  rw [elbow_formula _ _ ht,weighted_marks,lead_pair]
  unfold zeta moment phi;ring

theorem pair_next (t : ℕ) (A B : Forest h) :
    nextHook t (root A+root B) = zeta (t+2) (A+B) +
      ((t:ℚ)+1)*(phi t saved (root A+root B)-phi t U (root A+root B)) := by
  have e : phi t W (root A+root B) + (t:ℚ)*phi t U (root A+root B) =
      phi (t+2) W (A+B) := (transport _ _).symm.trans (lead_pair _ _ _)
  rw [next_formula,zeta]
  linear_combination e - weighted_marks t A B

theorem bare_J {A : Forest h} {n : ℕ} (p : Bare A n) : J (W A) = (X-1)*X^n := by
  induction p with
  | empty => simp
  | @next h F n p ih =>
    rw [W_root,raiseP,ih]
    apply unique
    · rw [dJ,derivative_mul,derivative_sub,derivative_X,derivative_one,
        derivative_X_pow_succ,pow_succ]
      have e := congrArg derivative ih
      rw [dJ,derivative_mul,derivative_sub,derivative_X,derivative_one] at e
      have g : X * derivative (X^n:P) = (n:P)*X^n := by
        cases n with
        | zero => simp
        | succ n => rw [derivative_X_pow_succ,pow_succ,map_add,map_natCast,map_one];push_cast;ring
      rw [e,map_add,map_natCast,map_one]
      linear_combination (X-1)*g
    · simp

theorem bare_W {A : Forest h} {n : ℕ} (p : Bare A n) :
    X*W A = (((n:P)+1)*X-(n:P))*X^n := by
  have e := congrArg derivative (bare_J p)
  rw [dJ,derivative_mul,derivative_sub,derivative_X,derivative_one] at e
  rw [e]
  cases n with
  | zero => simp
  | succ n => rw [derivative_X_pow_succ,pow_succ,map_add,map_natCast,map_one];push_cast;ring

theorem bare_U {A : Forest h} {n : ℕ} (p : Bare A n) :
    U (root A) = (X-1)*X^n := by rw [U_root,bare_J p]

theorem bare_saved {A : Forest h} {n : ℕ} (p : Bare A n) (pos : 0 < n) :
    saved (root A) = U (root A) := by
  cases p with
  | empty => omega
  | @next h F m hF =>
    rw [saved_root,bare_U hF,bare_U (.next hF),pow_succ];ring

/-- The marked path has an especially simple one-step shortening law. -/
theorem bare_PW {A : Forest h} {n : ℕ} (p : Bare A n) :
    PW (root A) = (X-1)*W A := by
  induction p with
  | empty => simp [raiseP]
  | @next h F n p ih =>
    rw [PW_root,raiseP,ih,U_root,W_root,raiseP]
    have e : J ((X-1)*W F) + J (J (W F)) = (X-1)*J (W F) := by
      apply unique
      · simp [derivative_mul,add_comm]
      · simp
    linear_combination e

theorem bare_pre {A : Forest h} {n : ℕ} (p : Bare A (n+1)) :
    ∃ S : Forest h, Bare S n ∧ PW A = (X-1)*W S := by
  -- No height cast: rebuild a path of the shortened length at the same bound.
  induction n generalizing h with
  | zero =>
    cases p with
    | next p =>
      cases p
      exact ⟨0,.empty,by simp [raiseP]⟩
  | succ n ih =>
    cases p with
    | @next h F _ p =>
      obtain ⟨S,b,e⟩ := ih p
      have eq : W F = W (root S) := by
        have g : J (W F) = J (W (root S)) := (bare_J p).trans (bare_J (.next b)).symm
        simpa using congrArg derivative g
      exact ⟨root S,.next b,by rw [bare_PW p,eq]⟩
end Bonsai.Harmonic
