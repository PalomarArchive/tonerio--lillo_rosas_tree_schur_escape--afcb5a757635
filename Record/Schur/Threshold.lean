module

public import Record.Schur.Primitive

@[expose] public section

/-! The signed-threshold transform is defined by grafting; its Euler identity
relates the analytic argument directly to `Bonsai.cuts`, with multiplicities. -/
noncomputable section
open Polynomial Multiset
namespace Bonsai.Harmonic
variable {h : ℕ}

def W : {h : ℕ} → Forest h → P
  | 0, _ => 1
  | h+1, F => (F.map (fun t => raiseP (W (h := h) t))).prod

@[simp] theorem W_zero : W (0 : Forest h) = 1 := by cases h <;> simp [W]
@[simp] theorem W_add (F G : Forest h) : W (F+G) = W F*W G := by cases h <;> simp [W]
@[simp] theorem W_root (F : Forest h) : W (root F) = raiseP (W F) := by
  rw [W]
  exact (congrArg Multiset.prod (Multiset.map_singleton (fun t : Forest h => raiseP (W t)) F)).trans
    (prod_singleton _)
@[simp] theorem W_nsmul (n : ℕ) (F : Forest h) : W (n • F) = W F ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,W_add,ih,pow_succ]

theorem W_one (F : Forest h) : eval 1 (W F) = 1 := by
  induction h with
  | zero => simp [W]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t F iF =>
      rw [← singleton_add]
      change eval 1 (W (root (h := h) t + F)) = 1
      rw [W_add,W_root,raiseP,eval_mul,iF,eval_add,eval_mul,ih,endJ]
      simp

def E (p : P) := X*derivative p

theorem E_raise (p : P) (e : eval 1 p = 1) : E (raiseP p) = raiseP p + 1 + raiseP (E p) := by
  have h : J (X*derivative p) = X*p-1-J p := by
    apply unique
    · simp [derivative_mul]
    · simp [e]
  simp only [E,raiseP,derivative_add,derivative_mul,derivative_X,dJ,h]; ring

theorem raise_sum {ι : Type} (s : Multiset ι) (f : ι → P) :
    raiseP (s.map f).sum = (s.map fun i => raiseP (f i)).sum := by
  induction s using Multiset.induction_on <;> simp_all

theorem raise_nat (n : ℕ) (p : P) : raiseP (n*p) = n*raiseP p := by
  simpa using raise_C (n:ℚ) p

/-- Polynomial Euler (cut) equation. The plus sign reflects one minus per record. -/
theorem euler (F : Forest h) : E (W F) = (size F:P)*W F + ((cuts F).map fun q => W q.2).sum := by
  induction h with
  | zero => simp [E,W,cuts,size]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp [E]
    | cons t F iF =>
      let G : Forest h := t
      have r : E (W (root G)) = (size (root G):P)*W (root G) +
          ((cuts (root G)).map fun q => W q.2).sum := by
        rw [W_root,E_raise _ (W_one G),ih G,raise_add,raise_sum,raise_nat,cuts_root,
          map_cons,sum_cons,W_zero,map_map,size_root]
        simp only [Function.comp_apply,W_root,Nat.cast_succ]; ring
      rw [← singleton_add]
      change E (W (root G + F)) = (size (root G+F):P)*W (root G + F) +
        ((cuts (root G+F)).map fun q => W q.2).sum
      rw [cuts_add,Multiset.map_add,Multiset.sum_add,map_map,map_map,size_add,W_add]
      have d (p q : P) : E (p*q) = E p*q + E q*p := by unfold E; rw [derivative_mul]; ring
      rw [d,r,iF]
      have aux (U V : Forest (h+1)) :
          ((cuts U).map ((fun q => W q.2) ∘ beside V)).sum =
            ((cuts U).map (fun q => W q.2)).sum * W V := by
        rw [← sum_map_mul_right]
        apply congrArg Multiset.sum
        apply map_congr rfl
        intro q _
        exact W_add q.2 V
      rw [aux,aux,Nat.cast_add]; ring

def moment (j : ℕ) (F : Forest h) := mean (X^j * W F)

theorem mean_sum {ι : Type} (s : Multiset ι) (f : ι → P) :
    mean (s.map f).sum = (s.map fun i => mean (f i)).sum := by
  induction s using Multiset.induction_on <;> simp_all

theorem moment_eq (j : ℕ) (F : Forest h) :
    ((size F:ℚ)+j+1)*moment j F = 1 - ((cuts F).map fun q => moment j q.2).sum := by
  have e : derivative (X^(j+1)*W F) =
      (↑(size F+j+1) : P)*(X^j*W F) + X^j*((cuts F).map fun q => W q.2).sum := by
    rw [derivative_mul,derivative_X_pow_succ,pow_succ, mul_assoc (X^j) X,
      show X * derivative (W F) = _ from euler F]
    simp only [_root_.map_add,map_natCast,map_one,Nat.cast_add,Nat.cast_one]; ring
  have he := mean_deriv (X^(j+1)*W F)
  rw [e,mean_add,mean_nat,← sum_map_mul_left,mean_sum] at he
  simp only [eval_mul,eval_pow,eval_X,one_pow,W_one,one_mul,zero_pow (Nat.succ_ne_zero j),
    zero_mul,sub_zero,Nat.cast_add,Nat.cast_one] at he
  unfold moment
  exact eq_sub_of_add_eq he

/-- Q₁ is always available at a component. Pair components off except for the
one or two needed to produce a desired nonzero harmonic. -/
structure Levels (F : Forest h) : Prop where
  even : Even F.card → Has 0 (W F)
  odd : Odd F.card → Has 1 (W F)
  two : Even F.card → F ≠ 0 → Has 2 (W F)

theorem Levels.next {F : Forest h} (s : Levels F) :
    Has 1 (W (root F)) ∧ (F ≠ 0 → Has 2 (W (root F))) := by
  rw [W_root]
  rcases Nat.even_or_odd F.card with he|ho
  · refine ⟨(s.even he).lift_raise ?_,fun hn => (s.two he hn).lift_raise raise_Q2.2⟩
    rw [Q_zero,raise_one]; exact has_Q 1
  · exact ⟨(s.odd ho).lift_raise raise_Q1.1,fun _ => (s.odd ho).lift_raise raise_Q1.2⟩

theorem levels (F : Forest h) : Levels F := by
  have empty (i : ℕ) : Levels (0 : Forest i) := by
    constructor
    · intro _; rw [W_zero]; exact has_Q 0
    · simp
    · simp
  induction h with
  | zero =>
    have z : F = 0 := eq_zero_of_forall_notMem fun x _ => Empty.elim x
    rw [z]; exact empty _
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => exact empty _
    | cons t F iF =>
      let G : Forest h := t
      have a := (ih G).next.1
      have eq : W (t ::ₘ F) = W F * W (root G) := by rw [← singleton_add,W_add,mul_comm]; rfl
      constructor
      · rw [eq,card_cons]
        intro he
        exact (iF.odd (by rw [Nat.even_add_one,Nat.not_even_iff_odd] at he; exact he)).pair a pair11_0
      · rw [eq,card_cons]
        intro ho
        exact (iF.even (by rw [Nat.odd_add_one,Nat.not_odd_iff_even] at ho; exact ho)).zero_mul a
      · rw [eq,card_cons]
        intro he _
        exact (iF.odd (by rw [Nat.even_add_one,Nat.not_even_iff_odd] at he; exact he)).pair a pair11_2

theorem W_pos (F : Forest h) : Pos (W F) := by
  rcases Nat.even_or_odd F.card with he|ho
  · exact ((levels F).even he).pos
  · exact ((levels F).odd ho).pos

theorem moment_strict (j : ℕ) (F : Forest h) : 0 < moment (j+1) F := by
  have xx : Has 0 (X:P) ∧ Has 1 (X:P) := by
    have e : C (2:ℚ)*X = Q 0+Q 1 := by rw [Q_zero,Q_one,Y,map_ofNat]; ring
    constructor
    · apply Has.unscale (c := 2) _ (by norm_num)
      rw [e]; exact (has_Q 0).add (pos_Q 1)
    · apply Has.unscale (c := 2) _ (by norm_num)
      rw [e,add_comm]; exact (has_Q 1).add (pos_Q 0)
  have xp : Has 0 (X^(j+1)) ∧ Has 1 (X^(j+1)) := by
    induction j with
    | zero => simpa using xx
    | succ j ih => rw [pow_succ]; exact ⟨ih.1.zero_mul xx.1,ih.1.zero_mul xx.2⟩
  rcases Nat.even_or_odd F.card with he|ho
  · exact (xp.1.zero_mul ((levels F).even he)).strict
  · exact (xp.2.pair ((levels F).odd ho) pair11_0).strict

/-- Complete vanishing criterion for the integral of the signed forest. -/
theorem mean_criterion (F : Forest (h+1)) : mean (W F) = 0 ↔
    F.card = 1 ∨ (Odd F.card ∧ F = F.card • leaf h) := by
  constructor
  · intro z
    have ho : Odd F.card := by
      rcases Nat.even_or_odd F.card with he|ho
      · exact ((levels F).even he).strict.ne' z |>.elim
      · exact ho
    by_cases h1 : F.card = 1
    · exact .inl h1
    refine .inr ⟨ho,?_⟩
    have leaves : ∀ t ∈ F, (t : Forest h) = 0 := by
      intro t ht
      by_contra hn
      obtain ⟨G,rfl⟩ := exists_cons_of_mem ht
      rw [card_cons,Nat.odd_add_one,Nat.not_odd_iff_even] at ho
      have ng : G ≠ 0 := by rintro rfl; simp at h1
      have a := (levels (h := h) t).next.2 hn
      rw [← singleton_add,W_add] at z
      exact (a.pair ((levels G).two ho ng) pair22_0).strict.ne' z
    clear z ho h1
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t G ih =>
      have ht : t = (0 : Forest h) := leaves t (mem_cons_self ..)
      rw [card_cons,succ_nsmul,add_comm (_ • leaf h),← singleton_add,← ih (fun x hx => leaves x (mem_cons_of_mem hx)),ht]
      rfl
  · rintro (h1|⟨ho,hf⟩)
    · obtain ⟨t,rfl⟩ := card_eq_one.mp h1
      change mean (W (root (h := h) t)) = 0
      rw [W_root,mean_raise]
    · rw [hf,W_nsmul,leaf,W_root,W_zero,raise_one,Q_one]
      exact odd_mean ho
end Bonsai.Harmonic
