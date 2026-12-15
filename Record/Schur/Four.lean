module

public import Record.Schur.Separator

@[expose] public section

/-! Four odd variables, evaluated by an exact threshold transform. This
gives a polynomial proof uniformly over arbitrarily large leaf counts. -/
noncomputable section
namespace Bonsai.Four
open Harmonic Polynomial Multiset Alphabet JT
variable {h : ℕ}

def op (p : P) : P := X*p + 4*J p

def V : {h : ℕ} → Forest h → P
  | 0, _ => 1
  | h+1, F => (F.map (fun t => op (V (h:=h) t))).prod

@[simp] theorem V_zero : V (0 : Forest h) = 1 := by cases h <;> simp [V]
@[simp] theorem V_add (F G : Forest h) : V (F+G) = V F * V G := by cases h <;> simp [V]
@[simp] theorem V_smul (F : Forest h) (n : ℕ) : V (n • F) = V F^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,V_add,ih,pow_succ]
@[simp] theorem V_root (F : Forest h) : V (root F) = op (V F) := by
  rw [V]
  exact (congrArg Multiset.prod (Multiset.map_singleton (fun t : Forest h => op (V t)) F)).trans
    (prod_singleton _)

theorem V_one (F : Forest h) : eval 1 (V F) = 1 := by
  induction h with
  | zero => simp [V]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t F iF =>
      rw [← singleton_add]
      change eval 1 (V (root (h:=h) t+F)) = 1
      rw [V_add,V_root,op,eval_mul,iF,eval_add,eval_mul,ih]
      simp

theorem E_op (p : P) (e : p.eval 1 = 1) : Harmonic.E (op p) = op (Harmonic.E p) + op p + 4 := by
  have h : J (X*derivative p) = X*p - 1 - J p := by
    apply Harmonic.unique
    · simp [derivative_mul]
    · simp [e]
  simp only [op,Harmonic.E,derivative_add,derivative_mul,derivative_X,derivative_ofNat,dJ,h]; ring

@[simp] theorem op_add (p q : P) : op (p+q) = op p+op q := by simp only [op,J_add];ring
@[simp] theorem op_nat (n : ℕ) (p : P) : op (n*p) = n*op p := by simp only [op,J_nat];ring

theorem op_sum {ι : Type} (s : Multiset ι) (f : ι → P) :
    op (s.map f).sum = (s.map fun i => op (f i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [op]
  | cons a s ih => simp [ih]

theorem euler_four (F : Forest h) : Harmonic.E (V F) = (size F:P)*V F +
    4*((cuts F).map fun q => V q.2).sum := by
  induction h with
  | zero => simp [Harmonic.E,V,cuts,size]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp [Harmonic.E]
    | cons t F iF =>
      let G : Forest h := t
      have r : Harmonic.E (V (root G)) = (size (root G):P)*V (root G) +
          4*((cuts (root G)).map fun q => V q.2).sum := by
        have four (p : P) : op (4*p) = 4*op p := by simpa using op_nat 4 p
        rw [V_root,E_op _ (V_one G),ih G,op_add,four,op_sum,op_nat,cuts_root,
          map_cons,sum_cons,V_zero,map_map,size_root]
        simp only [Function.comp_apply,V_root,Nat.cast_succ]; ring
      rw [← singleton_add]
      change Harmonic.E (V (root G + F)) = (size (root G+F):P)*V (root G + F) +
        4*((cuts (root G+F)).map fun q => V q.2).sum
      rw [cuts_add,Multiset.map_add,Multiset.sum_add,map_map,map_map,size_add,V_add,E_mul,r,iF]
      have aux (S T : Forest (h+1)) : ((cuts S).map ((fun q => V q.2) ∘ beside T)).sum =
          ((cuts S).map (fun q => V q.2)).sum * V T := by
        rw [← sum_map_mul_right]
        apply congrArg Multiset.sum;apply map_congr rfl
        intro q _;exact V_add q.2 T
      rw [aux,aux,Nat.cast_add];ring

def oddPoint (k : ℕ) : ℚ := (-1)^(k-1)*4

theorem V_eval (F : Forest h) : eval 0 (V F) = (-1:ℚ)^(size F)*powerSum F oddPoint := by
  induction F using WellFounded.induction (measure (size (h:=h))).wf with
  | h F ih =>
    by_cases z : size F=0
    · have emp : F = 0 := card_eq_zero.mp (Nat.eq_zero_of_le_zero (z ▸ Stem.components F))
      subst F;simp [powerSum,R,law]
    have pos := Nat.pos_of_ne_zero z
    have step := congrArg (eval (0:ℚ)) (euler_four F)
    simp only [Harmonic.E,eval_mul,eval_X,zero_mul,eval_add,eval_natCast,eval_ofNat,
      eval_multisetSum,map_map,Function.comp_def] at step
    apply mul_left_cancel₀ (show (size F:ℚ) ≠ 0 by positivity)
    have e : (size F:ℚ)*eval 0 (V F) = (-4:ℚ)*((cuts F).map fun q => eval 0 (V q.2)).sum := by
      linarith
    rw [e,powerSum,mul_left_comm (size F:ℚ),prune F pos,← sum_map_mul_left,← sum_map_mul_left]
    apply congrArg Multiset.sum;apply map_congr rfl
    intro q hq
    obtain ⟨hp,he⟩ := (cut_spec F).2 _ hq
    rw [ih _ (show size q.2 < size F by omega),← he]
    simp only [List.map_cons,List.prod_cons,Moves.R_mul,oddPoint,powerSum]
    have g := drop_sign q.1 (size q.2) hp
    linear_combination -4 * R q.2 (fun μ => (μ.map oddPoint).prod) * g

theorem odd_evaluation (F : Forest h) :
    eval 0 (spec 4 (record F)) = (-1:ℚ)^(size F)*eval 0 (V F) := by
  rw [spec_eval,V_eval,← mul_assoc,sign_sq,one_mul]
  unfold powerSum
  apply Moves.R_congr
  intro μ hp
  apply congrArg List.prod
  apply List.map_congr_left
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hp k hk).ne'
  simp [colour,oddPoint]
end Bonsai.Four
