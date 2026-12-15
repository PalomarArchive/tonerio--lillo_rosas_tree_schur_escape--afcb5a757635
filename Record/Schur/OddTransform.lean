module

public import Record.Schur.UniversalHook

@[expose] public section

/-! Equal odd variables in any number. The identity for the adjoint of a
graft is diagonal on moments except for a shift, which is the source of
the long hanging-stem obstruction. -/
noncomputable section
namespace Bonsai.Twig
open Harmonic Polynomial Multiset Alphabet JT
variable {h : ℕ}

def L (d : ℕ) (p : P) := X*p + (d:P)*J p

def profile (d : ℕ) : {h : ℕ} → Forest h → P
  | 0, _ => 1
  | h+1, F => (F.map (fun t => L d (profile d (h:=h) t))).prod

variable (d : ℕ)
@[simp] theorem empty : profile d (0:Forest h) = 1 := by cases h <;> simp [profile]
@[simp] theorem disjoint (F G : Forest h) : profile d (F+G) = profile d F * profile d G := by
  cases h <;> simp [profile]
@[simp] theorem graft (F : Forest h) : profile d (root F) = L d (profile d F) := by
  rw [profile]
  exact (congrArg Multiset.prod (Multiset.map_singleton (fun t : Forest h => L d (profile d t)) F)).trans
    (prod_singleton _)

theorem at_one (F : Forest h) : eval 1 (profile d F) = 1 := by
  induction h with
  | zero => simp [profile]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t F iF =>
      rw [← singleton_add]
      change eval 1 (profile d (root (h:=h) t+F)) = 1
      rw [disjoint,graft,L,eval_mul,iF,eval_add,eval_mul,ih];simp

theorem E_Ld (p : P) (e : p.eval 1 = 1) : Harmonic.E (L d p) = L d (Harmonic.E p) + L d p + d := by
  have h : J (X*derivative p) = X*p - 1 - J p := by
    apply Harmonic.unique
    · simp [derivative_mul]
    · simp [e]
  simp only [L,Harmonic.E,derivative_add,derivative_mul,derivative_X,derivative_natCast,dJ,h];ring

@[simp] theorem L_add (p q : P) : L d (p+q) = L d p+L d q := by simp only [L,J_add];ring
@[simp] theorem L_nat (n : ℕ) (p : P) : L d (n*p) = n*L d p := by simp only [L,J_nat];ring

theorem L_sum {ι : Type} (s : Multiset ι) (f : ι → P) :
    L d (s.map f).sum = (s.map fun i => L d (f i)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [L]
  | cons a s ih => simp [ih]

theorem euler_profile (F : Forest h) : Harmonic.E (profile d F) = (size F:P)*profile d F +
    (d:P)*((cuts F).map fun q => profile d q.2).sum := by
  induction h with
  | zero => simp [Harmonic.E,profile,cuts,size]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp [Harmonic.E]
    | cons t F iF =>
      let G : Forest h := t
      have r : Harmonic.E (profile d (root G)) = (size (root G):P)*profile d (root G) +
          (d:P)*((cuts (root G)).map fun q => profile d q.2).sum := by
        rw [graft,E_Ld _ _ (at_one d G),ih G,L_add,L_nat,L_nat,L_sum,cuts_root,
          map_cons,sum_cons,empty,Multiset.map_map,size_root]
        simp only [Function.comp_apply,graft,Nat.cast_succ]; ring
      rw [← singleton_add]
      change Harmonic.E (profile d (root G + F)) = (size (root G+F):P)*profile d (root G + F) +
        (d:P)*((cuts (root G+F)).map fun q => profile d q.2).sum
      rw [cuts_add,Multiset.map_add,Multiset.sum_add,Multiset.map_map,Multiset.map_map,size_add,disjoint,E_mul,r,iF]
      have aux (S T : Forest (h+1)) : ((cuts S).map ((fun q => profile d q.2) ∘ beside T)).sum =
          ((cuts S).map (fun q => profile d q.2)).sum * profile d T := by
        rw [← sum_map_mul_right]
        apply congrArg Multiset.sum;apply map_congr rfl
        intro q _;exact disjoint d q.2 T
      rw [aux,aux,Nat.cast_add];ring

def pt (d k : ℕ) : ℚ := (-1)^(k-1)*d

theorem profile_eval (F : Forest h) : eval 0 (profile d F) = (-1:ℚ)^(size F)*powerSum F (pt d) := by
  induction F using WellFounded.induction (measure (size (h:=h))).wf with
  | h F ih =>
    by_cases z : size F=0
    · have emp : F = 0 := card_eq_zero.mp (Nat.eq_zero_of_le_zero (z ▸ Stem.components F))
      subst F;simp [powerSum,R,law]
    have pos := Nat.pos_of_ne_zero z
    have step := congrArg (eval (0:ℚ)) (euler_profile d F)
    simp only [Harmonic.E,eval_mul,eval_X,zero_mul,eval_add,eval_natCast,
      eval_multisetSum,map_map,Function.comp_def] at step
    apply mul_left_cancel₀ (show (size F:ℚ) ≠ 0 by positivity)
    have e : (size F:ℚ)*eval 0 (profile d F) = -(d:ℚ)*((cuts F).map fun q => eval 0 (profile d q.2)).sum := by
      linarith
    rw [e,powerSum,mul_left_comm (size F:ℚ),prune F pos,← sum_map_mul_left,← sum_map_mul_left]
    apply congrArg Multiset.sum;apply map_congr rfl
    intro q hq
    obtain ⟨hp,he⟩ := (cut_spec F).2 _ hq
    rw [ih _ (show size q.2 < size F by omega),← he]
    simp only [List.map_cons,List.prod_cons,Moves.R_mul,pt,powerSum]
    have g := drop_sign q.1 (size q.2) hp
    linear_combination -(d:ℚ) * R q.2 (fun μ => (μ.map (pt d)).prod) * g

theorem odd_eval (F : Forest h) :
    eval 0 (spec d (record F)) = (-1:ℚ)^(size F)*eval 0 (profile d F) := by
  rw [spec_eval,profile_eval,← mul_assoc,sign_sq,one_mul]
  unfold powerSum
  apply Moves.R_congr
  intro μ hp
  apply congrArg List.prod
  apply List.map_congr_left
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hp k hk).ne'
  simp [colour,pt]

theorem deg_J (p : P) : (J p).natDegree ≤ p.natDegree+1 := by
  have he := natDegree_derivative (J p)
  rw [dJ] at he;omega

theorem degree_profile (F : Forest h) : (profile d F).natDegree ≤ size F := by
  induction h with
  | zero => simp [size,profile]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t F iF =>
      let G : Forest h := t
      rw [← singleton_add]
      change (profile d (root G+F)).natDegree ≤ size (root G+F)
      rw [disjoint,size_add (root G),size_root,graft,L]
      apply natDegree_mul_le.trans
      refine Nat.add_le_add ?_ iF
      apply (natDegree_add_le _ _).trans;rw [max_le_iff]
      have b := ih G
      constructor
      · exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
      · have e : (d:P).natDegree = 0 := by simpa only [map_natCast] using natDegree_C (d:ℚ)
        exact natDegree_mul_le.trans (by rw [e];have := deg_J (profile d G);omega)

/-- Shift and scalar rule, in denominator-free form. -/
theorem graft_moment (p : P) (j : ℕ) :
    ((j:ℚ)+1) * mean (X^j * L d p) = ((j:ℚ)+1-d)*mean (X^(j+1)*p) := by
  have h := mean_deriv (X^(j+1)*J p)
  have e : derivative (X^(j+1)*J p) =
      C ((j:ℚ)+1)*(X^j*J p)+X^(j+1)*p := by
    rw [derivative_mul,derivative_X_pow_succ,dJ,mul_assoc]
  rw [e,mean_add,mean_C,eval_mul,eval_mul,endJ,eval_pow,eval_pow,eval_X,eval_X,
    zero_pow (Nat.succ_ne_zero j),zero_mul,mul_zero,sub_zero] at h
  rw [L,mul_add,← mul_assoc (X^j),← pow_succ,mul_left_comm (X^j) (d:P),mean_add,mean_nat]
  linear_combination (d:ℚ)*h
end Bonsai.Twig
