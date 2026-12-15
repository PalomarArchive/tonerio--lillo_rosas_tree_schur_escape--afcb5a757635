module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Record.Schur.Signs

@[expose] public section

/-! Complete transport formula for the first possible hook after any stem.
Only rational polynomial identities and the shipped cut law are needed.
The empty input has an exceptional endpoint contribution; U is multiplicative
on a forest, NOT the primitive of the entire child product of that forest. -/
noncomputable section
namespace Bonsai.Harmonic
open Polynomial Multiset
variable {h : ℕ}

def U : {h : ℕ} → Forest h → P
  | 0, _ => 1
  | h+1, F => (F.map (fun t => J (W (h := h) t))).prod

@[simp] theorem U_zero : U (0 : Forest h) = 1 := by cases h <;> simp [U]
@[simp] theorem U_add (F G : Forest h) : U (F+G) = U F*U G := by cases h <;> simp [U]
@[simp] theorem U_root (F : Forest h) : U (root F) = J (W F) := by
  rw [U]
  exact (congrArg Multiset.prod (Multiset.map_singleton (fun t : Forest h => J (W t)) F)).trans
    (prod_singleton _)
@[simp] theorem U_nsmul (n : ℕ) (F : Forest h) : U (n • F) = U F ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,U_add,ih,pow_succ]

theorem U_one (F : Forest h) : eval 1 (U F) = if size F = 0 then 1 else 0 := by
  induction h with
  | zero => simp [U,size]
  | succ h _ =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t F _ =>
      rw [← singleton_add]
      change eval 1 (U (root (h:=h) t + F)) = if size (root (h:=h) t + F) = 0 then 1 else 0
      rw [U_add,U_root,eval_mul,endJ,zero_mul,size_add (root (h:=h) t),size_root,
        ite_eq_right (by omega)]

theorem J_sum {ι : Type} (s : Multiset ι) (f : ι → P) :
    J (s.map f).sum = (s.map fun i => J (f i)).sum := by
  induction s using Multiset.induction_on <;> simp_all

theorem J_nat (n : ℕ) (p : P) : J (n*p) = n*J p := by simpa using J_C (n:ℚ) p

theorem U_euler_root (F : Forest h) : E (U (root F)) = (size (root F):P)*U (root F) +
    ((cuts (root F)).map fun q => U q.2).sum := by
  have e : J (E (W F)) = X*W F-1-J (W F) := by
    apply unique
    · simp [derivative_mul,E]
    · simp [W_one]
  rw [euler,J_add,J_sum,J_nat] at e
  rw [U_root,cuts_root,map_cons,sum_cons,U_zero,map_map,size_root,Nat.cast_succ]
  simp only [Function.comp_def,E,dJ,U_root]
  linear_combination -e

theorem U_euler (F : Forest h) : E (U F) = (size F:P)*U F + ((cuts F).map fun q => U q.2).sum := by
  cases h with
  | zero => simp [E,U,cuts,size]
  | succ h =>
    induction F using Multiset.induction_on with
    | empty => simp [E]
    | cons t F iF =>
      let G : Forest h := t
      rw [← singleton_add]
      change E (U (root G + F)) = (size (root G+F):P)*U (root G + F) +
        ((cuts (root G+F)).map fun q => U q.2).sum
      rw [cuts_add,Multiset.map_add,Multiset.sum_add,map_map,map_map,size_add,U_add]
      have d (p q : P) : E (p*q) = E p*q + E q*p := by unfold E; rw [derivative_mul]; ring
      rw [d,U_euler_root,iF]
      have aux (S T : Forest (h+1)) : ((cuts S).map ((fun q => U q.2) ∘ beside T)).sum =
          ((cuts S).map (fun q => U q.2)).sum * U T := by
        rw [← sum_map_mul_right]
        apply congrArg Multiset.sum
        apply map_congr rfl
        intro q _
        exact U_add q.2 T
      rw [aux,aux,Nat.cast_add];ring

def umoment (j : ℕ) (F : Forest h) := mean (X^j * U F)

theorem umoment_eq (j : ℕ) (F : Forest h) :
    ((size F:ℚ)+j+1)*umoment j F = (if size F = 0 then 1 else 0) -
      ((cuts F).map fun q => umoment j q.2).sum := by
  have e : derivative (X^(j+1)*U F) =
      (↑(size F+j+1) : P)*(X^j*U F) + X^j*((cuts F).map fun q => U q.2).sum := by
    rw [derivative_mul,derivative_X_pow_succ,pow_succ, mul_assoc (X^j) X,
      show X * derivative (U F) = _ from U_euler F]
    simp only [_root_.map_add,map_natCast,map_one,Nat.cast_add,Nat.cast_one]; ring
  have he := mean_deriv (X^(j+1)*U F)
  rw [e,mean_add,mean_nat,← sum_map_mul_left,mean_sum] at he
  simp only [eval_mul,eval_pow,eval_X,one_pow,U_one,one_mul,zero_pow (Nat.succ_ne_zero j),
    zero_mul,sub_zero,Nat.cast_add,Nat.cast_one] at he
  unfold umoment
  exact eq_sub_of_add_eq he

theorem transport (t : ℕ) (F : Forest h) : lead t F = moment t F + t*umoment t F := by
  induction F using WellFounded.induction (measure (size (h := h))).wf with
  | h F ih =>
    apply mul_left_cancel₀ (show ((t+1+size F:ℕ):ℚ) ≠ 0 by positivity)
    have e : ((cuts F).map fun q => lead t q.2).sum =
        ((cuts F).map fun q => moment t q.2).sum + t*((cuts F).map fun q => umoment t q.2).sum := by
      rw [← sum_map_mul_left,← sum_map_add]
      apply congrArg Multiset.sum
      apply map_congr rfl
      intro q hq
      have sp := (cut_spec F).2 q hq
      exact ih q.2 (show size q.2 < size F by omega)
    rw [lead_step,e,show ((t+1+size F:ℕ):ℚ) = (size F:ℚ)+t+1 by push_cast; ring,
      mul_add, mul_left_comm _ (t:ℚ),moment_eq,umoment_eq]
    split <;> push_cast <;> ring

/-- The empty forest is kept separate in the differential version. -/
theorem differential (t : ℕ) (F : Forest h) (ne : size F ≠ 0) :
    lead t F = mean (X^t * (W F - derivative (X*U F))) := by
  have e := mean_deriv (X^(t+1)*U F)
  have d : derivative (X^(t+1)*U F) = (t:P)*(X^t*U F)+X^t*derivative (X*U F) := by
    rw [derivative_mul,derivative_X_pow_succ,derivative_mul]
    simp only [_root_.map_add,map_natCast,map_one,derivative_X,pow_succ];ring
  rw [d,mean_add,mean_nat] at e
  simp only [eval_mul,eval_pow,eval_X,one_pow,U_one,ite_eq_right ne,one_mul,
    zero_pow (Nat.succ_ne_zero t),zero_mul,sub_zero] at e
  rw [transport,mul_sub,mean_sub,moment,umoment]
  linarith

theorem Euler_inverse (s : ℕ) (p : P) : ∃ q : P, p = ((s:P)+1)*q + X * derivative q := by
  induction p using Polynomial.induction_on' with
  | add p q il ir =>
    obtain ⟨a,rfl⟩ := il
    obtain ⟨b,rfl⟩ := ir
    exact ⟨a+b,by rw [derivative_add];ring⟩
  | monomial n a =>
    let b := a/((s:ℚ)+1+n)
    have eq : C a = ((s:P)+1+n)*C b := by
      have hb : a = ((s:ℚ)+1+n)*b := by unfold b; field_simp
      simpa only [_root_.map_mul,_root_.map_add,map_natCast,map_one] using
        congrArg (C : ℚ →+* P) hb
    refine ⟨C b*X^n,?_⟩
    rw [← C_mul_X_pow_eq_monomial,eq]
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_C_mul,derivative_X_pow_succ,pow_succ,_root_.map_add,map_natCast,map_one]
      push_cast;ring

/-- Rational Hilbert-Gram positivity by repeated polynomial completion of squares. -/
theorem square_mean (s : ℕ) (p : P) : 0 ≤ mean (X^s*p^2) := by
  induction d : p.natDegree using Nat.strong_induction_on generalizing p s with
  | ind n ih =>
    obtain ⟨q,hq⟩ := Euler_inverse s p
    have e : derivative (X^(s+1)*q^2) =
        ((s:P)+1)*X^s*q^2 + 2*X^(s+1)*q*derivative q := by
      rw [derivative_mul,derivative_X_pow_succ,derivative_pow,map_natCast];norm_num;ring
    have de : X^s*p^2 = (↑(s+1:ℕ):P)*derivative (X^(s+1)*q^2) + X^(s+2)*(derivative q)^2 := by
      rw [e,hq];push_cast;ring
    rw [de,mean_add,mean_nat,mean_deriv]
    simp only [eval_mul,eval_pow,eval_X,one_pow,one_mul,zero_pow (Nat.succ_ne_zero s),
      zero_mul,sub_zero]
    apply add_nonneg (by positivity)
    by_cases h : q.natDegree = 0
    · simp [derivative_eq_zero.mpr h]
    have hd : q.natDegree = p.natDegree := by
      have he : derivative (X^(s+1)*q) = X^s * p := by
        rw [derivative_mul,derivative_X_pow_succ,pow_succ,hq,_root_.map_add,map_natCast,map_one];ring
      have nq : q ≠ 0 := fun z => h (by rw [z];simp)
      have np : p ≠ 0 := by
        intro hp
        rw [hp,mul_zero,derivative_eq_zero,natDegree_mul (by simp) nq,natDegree_X_pow] at he
        omega
      have g := congrArg Polynomial.natDegree he
      rw [natDegree_derivative,natDegree_mul (by simp) nq,natDegree_mul (by simp) np,
        natDegree_X_pow,natDegree_X_pow] at g
      omega
    exact ih _ (show (derivative q).natDegree < n by have := natDegree_derivative_lt h;omega) _ _ rfl

theorem twin_split (t : ℕ) (F : Forest h) : 0 < lead (t+1) (F+F) := by
  rw [transport]
  refine add_pos_of_pos_of_nonneg (moment_strict _ _) (mul_nonneg (by positivity) ?_)
  rw [umoment,U_add,← sq]
  exact square_mean _ _
end Bonsai.Harmonic
