module

public import Record.Schur.Rim

@[expose] public section

/-! Fixed-point marking without formal series: mark a component (with
multiplicity) and propagate the linear term. The Euler equation now has one
extra unmarked remainder precisely when the cut is a singleton. -/
noncomputable section
namespace Bonsai.Harmonic
open Multiset Polynomial
open scoped Classical
variable {h : ℕ}

def mark (b : Forest (h+1) → P) (f : Forest h → P) (F : Forest (h+1)) : P :=
  (F.map fun t => f t * b (F.erase t)).sum

theorem mark_add (b : Forest (h+1) → P) (f : Forest h → P)
    (mul : ∀ A B, b (A+B) = b A*b B) (F G : Forest (h+1)) :
    mark b f (F+G) = mark b f F*b G + b F*mark b f G := by
  unfold mark
  rw [Multiset.map_add,Multiset.sum_add,← sum_map_mul_right,← sum_map_mul_left]
  congr 1
  · apply congrArg Multiset.sum; apply map_congr rfl
    intro t ht
    rw [erase_add_left_pos G ht,mul]; ring
  · apply congrArg Multiset.sum; apply map_congr rfl
    intro t ht
    rw [erase_add_right_pos F ht,mul]; ring

theorem mark_root (b : Forest (h+1) → P) (f : Forest h → P) (unit : b 0 = 1) (F : Forest h) :
    mark b f (root F) = f F := by
  unfold mark root
  rw [map_singleton,sum_singleton,erase_singleton,unit,mul_one]

def PW : {h : ℕ} → Forest h → P
  | 0, _ => 0
  | h+1, F => mark (h:=h) W (fun t => raiseP (PW t) + J (U t)) F

def PU : {h : ℕ} → Forest h → P
  | 0, _ => 0
  | h+1, F => mark (h:=h) U (fun t => J (PW t + U t)) F

def saved : {h : ℕ} → Forest h → P
  | 0, _ => 0
  | h+1, F => mark (h:=h) U (fun t => X*U t) F

@[simp] theorem PW_empty : PW (0 : Forest h) = 0 := by cases h <;> simp [PW,mark]
@[simp] theorem PU_empty : PU (0 : Forest h) = 0 := by cases h <;> simp [PU,mark]
@[simp] theorem saved_empty : saved (0 : Forest h) = 0 := by cases h <;> simp [saved,mark]

@[simp] theorem PW_add (A B : Forest h) : PW (A+B) = PW A*W B + W A*PW B := by
  cases h with
  | zero => simp [PW]
  | succ h => rw [PW,PW,PW];exact mark_add _ _ W_add A B
@[simp] theorem PU_add (A B : Forest h) : PU (A+B) = PU A*U B + U A*PU B := by
  cases h with
  | zero => simp [PU]
  | succ h => rw [PU,PU,PU];exact mark_add _ _ U_add A B
@[simp] theorem saved_add (A B : Forest h) : saved (A+B) = saved A*U B + U A*saved B := by
  cases h with
  | zero => simp [saved]
  | succ h => rw [saved,saved,saved];exact mark_add _ _ U_add A B

@[simp] theorem PW_root (F : Forest h) : PW (root F) = raiseP (PW F)+J (U F) := by
  rw [PW];exact mark_root _ _ W_zero F
@[simp] theorem PU_root (F : Forest h) : PU (root F) = J (PW F+U F) := by
  rw [PU];exact mark_root _ _ U_zero F
@[simp] theorem saved_root (F : Forest h) : saved (root F) = X*U F := by
  rw [saved];exact mark_root _ _ U_zero F

theorem ends (F : Forest h) : eval 1 (PW F) = 0 ∧ eval 1 (PU F) = 0 ∧
    eval 1 (saved F) = if size F = 1 then 1 else 0 := by
  induction h with
  | zero => simp [PW,PU,saved,size]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t F iF =>
      let A : Forest h := t
      rw [← singleton_add]
      change eval 1 (PW (root A+F)) = 0 ∧ eval 1 (PU (root A+F)) = 0 ∧
        eval 1 (saved (root A+F)) = if size (root A+F) = 1 then 1 else 0
      rw [PW_add,PU_add,saved_add,PW_root,PU_root,saved_root,U_root,size_add,size_root]
      simp [raiseP,(ih A).1,iF.1,iF.2.1,U_one]
      split_ifs <;> norm_num <;> omega

-- b is the background channel; m is a marked linear term.
def JetEq (b m : Forest h → P) (cutLeaf : Bool) (F : Forest h) :=
  E (m F) = (size F:P)*m F + ((cuts F).map fun q =>
    m q.2 + if cutLeaf = true ∧ q.1=1 then b q.2 else 0).sum

theorem E_mul (p q : P) : E (p*q) = E p*q+p*E q := by unfold E;rw [derivative_mul];ring
theorem E_add (p q : P) : E (p+q) = E p+E q := by unfold E;rw [derivative_add,mul_add]

theorem jet_add (b m : Forest h → P) (leaf : Bool)
    (eb : ∀ F, E (b F) = (size F:P)*b F + ((cuts F).map fun q => b q.2).sum)
    (mb : ∀ F G, b (F+G) = b F*b G) (mm : ∀ F G, m (F+G) = m F*b G+b F*m G)
    (F G : Forest h) (hf : JetEq b m leaf F) (hg : JetEq b m leaf G) : JetEq b m leaf (F+G) := by
  let x := fun q : ℕ × Forest h => m q.2 + if leaf = true ∧ q.1=1 then b q.2 else 0
  have aux (S T : Forest h) : ((cuts S).map (x ∘ beside T)).sum =
      ((cuts S).map x).sum * b T + ((cuts S).map (fun q => b q.2)).sum * m T := by
    rw [← sum_map_mul_right,← sum_map_mul_right,← sum_map_add]
    apply congrArg Multiset.sum
    apply map_congr rfl
    intro q _
    simp only [Function.comp_apply,x,beside,mm,mb]
    split <;> ring
  change E (m (F+G)) = (size (F+G):P)*m (F+G)+((cuts (F+G)).map x).sum
  rw [cuts_add,Multiset.map_add,Multiset.sum_add,map_map,map_map,aux,aux,
    mm,E_add,E_mul,E_mul,hf,hg,eb,eb,size_add,Nat.cast_add]
  unfold x;ring

theorem E_J (p : P) : E (J p) = J (E p)+J p+C (p.eval 1) := by
  have e : J (E p) = X*p - J p - C (p.eval 1) := by
    apply unique
    · simp [derivative_mul,E]
    · simp
  rw [e];unfold E;rw [dJ];ring

theorem E_L (p : P) : E (raiseP p) = raiseP (E p)+raiseP p+C (p.eval 1) := by
  rw [raiseP,E_add,E_mul,E_J,raiseP]
  simp only [E,derivative_X]; ring

theorem jet_PW_root (F : Forest h) (hf : JetEq W PW true F) : JetEq W PW true (root F) := by
  unfold JetEq at *
  rw [PW_root,E_add,E_L,E_J,(ends F).1,U_one,hf,U_euler,raise_add,raise_nat,raise_sum,
    J_add,J_nat,J_sum,cuts_root,map_cons,sum_cons,map_map,PW_empty,W_zero,size_root,Nat.cast_succ]
  simp only [Function.comp_def,PW_root,W_root,zero_add,true_and,
    _root_.map_zero,apply_ite C,map_one]
  have e : ((cuts F).map (fun x => raiseP (PW x.2 + if x.1 = 1 then W x.2 else 0))).sum +
      ((cuts F).map (fun x => J (U x.2))).sum =
      ((cuts F).map (fun q => raiseP (PW q.2)+J (U q.2) + if q.1=1 then raiseP (W q.2) else 0)).sum := by
    rw [← sum_map_add]
    apply congrArg Multiset.sum;apply map_congr rfl
    intro q _
    split <;> simp [add_right_comm]
  simp only [show size F+1=1 ↔ size F=0 by omega]
  linear_combination e

theorem jet_PW (F : Forest h) : JetEq W PW true F := by
  induction h with
  | zero => simp [JetEq,E,size,cuts,PW]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp [JetEq,E]
    | cons t F iF =>
      rw [← singleton_add]
      exact jet_add W PW true euler W_add PW_add _ _ (jet_PW_root _ (ih t)) iF

theorem jet_PU_root (F : Forest h) : JetEq U PU true (root F) := by
  unfold JetEq
  have hf := jet_PW F
  unfold JetEq at hf
  rw [PU_root,E_J,E_add,hf,U_euler,eval_add,(ends F).1,U_one,cuts_root,map_cons,
    sum_cons,map_map,PU_empty,U_zero,size_root,Nat.cast_succ]
  simp only [Function.comp_def,PU_root,U_root,zero_add,true_and,J_add,J_nat,J_sum,
    apply_ite C,map_one]
  have e : ((cuts F).map (fun x => J (PW x.2 + if x.1=1 then W x.2 else 0))).sum +
      ((cuts F).map (fun x => J (U x.2))).sum =
      ((cuts F).map (fun q => J (PW q.2)+J (U q.2) + if q.1=1 then J (W q.2) else 0)).sum := by
    rw [← sum_map_add]
    apply congrArg Multiset.sum;apply map_congr rfl
    intro q _
    split <;> simp [add_right_comm]
  simp only [J_add] at e
  simp only [show size F+1=1 ↔ size F=0 by omega,_root_.map_zero]
  linear_combination e

theorem jet_PU (F : Forest h) : JetEq U PU true F := by
  cases h with
  | zero => simp [JetEq,E,size,cuts,PU]
  | succ h =>
    induction F using Multiset.induction_on with
    | empty => simp [JetEq,E]
    | cons t F iF =>
      rw [← singleton_add]
      exact jet_add U PU true U_euler U_add PU_add _ _ (jet_PU_root (h:=h) t) iF

theorem jet_saved_root (F : Forest h) : JetEq U saved false (root F) := by
  unfold JetEq
  rw [saved_root,E_mul,U_euler,cuts_root,map_cons,sum_cons,map_map,saved_empty,size_root]
  simp only [Function.comp_def,saved_root,Bool.false_eq_true,false_and,↓reduceIte,
    add_zero,zero_add,sum_map_mul_left,Nat.cast_succ]
  simp only [E,derivative_X];ring

theorem jet_saved (F : Forest h) : JetEq U saved false F := by
  cases h with
  | zero => simp [JetEq,E,size,cuts,saved]
  | succ h =>
    induction F using Multiset.induction_on with
    | empty => simp [JetEq,E]
    | cons t F iF =>
      rw [← singleton_add]
      exact jet_add U saved false U_euler U_add saved_add _ _ (jet_saved_root (h:=h) t) iF
end Bonsai.Harmonic
