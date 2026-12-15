module

public import Record.Broom.Tail

/-! A uniform obstruction with an arbitrary (not necessarily discrete) core. -/

@[expose] public section
noncomputable section
namespace Bonsai.Stem
open Multiset Moves
variable {h m : ℕ}

theorem void (F : Forest 0) : F = 0 := by
  apply eq_zero_of_forall_notMem
  intro t _
  exact Empty.elim t

theorem components (F : Forest h) : F.card ≤ size F := by
  cases h with
  | zero => rw [void F]; simp
  | succ h =>
    rw [size]
    have e : ((F.map fun _ => (1:ℕ)).sum) = F.card := by
      simp [map_const']
    apply e.ge.trans
    exact sum_map_le_sum_map _ _ (fun _ _ => Nat.succ_pos _)

theorem one_cut {F : Forest h} (c : F.card = 1) :
    ∃ S : Multiset (ℕ × Forest h), cuts F = (size F,0) ::ₘ S ∧ ∀ q ∈ S, q.2.card = 1 := by
  cases h with
  | zero => rw [void F] at c; simp at c
  | succ h =>
    obtain ⟨t,rfl⟩ := card_eq_one.mp c
    let T : Forest h := t
    refine ⟨(cuts T).map (fun q => (q.1,root q.2)), ?_, ?_⟩
    · change cuts (root T) = (size (root T),0) ::ₘ _
      rw [cuts_root,size_root]
    · intro q hq
      obtain ⟨p,_,rfl⟩ := mem_map.mp hq
      exact card_singleton _

theorem remain (F : Forest h) (q : ℕ × Forest h) (hq : q ∈ cuts F) :
    F.card ≤ q.2.card+1 := by
  induction F using Multiset.induction_on generalizing q with
  | empty => simp at hq
  | cons t A ih =>
    rw [← singleton_add, cuts_add] at hq
    rw [card_cons]
    rcases mem_add.mp hq with ha|hb
    · obtain ⟨u,_,rfl⟩ := mem_map.mp ha
      simp only [beside, card_add]; omega
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hb
      have v := ih u hu
      simp only [beside,card_add,card_singleton]; omega

theorem empty_edge (h : ℕ) (hm : 0 < m) : edge m 0 (plant m (0 : Forest h)) = 1 := by
  have b : Bare (plant m (0 : Forest h)) m := by
    clear hm
    induction m with
    | zero => exact .empty
    | succ m ih => exact .next ih
  rw [edge, ite_eq_left rfl, spectrum, bare_equal b]
  change spectrum (path m) 1 ![m-1] ![0] = 1
  rw [path_spectrum, line]
  simp [Nat.sub_add_cancel hm]

theorem estimate (F : Forest h) (pos : 0 < size F) (le : size F ≤ m) :
    (F.card = 1 → edge m (size F) (plant m F) = 0) ∧
    (2 ≤ F.card → edge m (size F) (plant m F) ≤ -1 / (↑(m+size F:ℕ):ℚ)) := by
  induction F using WellFounded.induction (measure (size (h := h))).wf with
  | h F ih =>
    have mp : 0 < m := by omega
    have np : 0 < ((m+size F:ℕ):ℚ) := by positivity
    have step := edge_recurrence F pos le
    let val := fun q : ℕ × Forest h => edge m (size q.2) (plant m q.2)
    constructor
    · intro h₁
      obtain ⟨S,e,hS⟩ := one_cut h₁
      have eq : S.map val = S.map (fun _ => (0:ℚ)) := by
        apply map_congr rfl
        intro q hq
        have v := (cut_spec F).2 q (by rw [e]; exact mem_cons_of_mem hq)
        have s := components q.2
        have c := hS q hq
        exact (ih q.2 (by change size q.2 < size F; omega) (by omega) (by omega)).1 c
      apply mul_left_cancel₀ np.ne'
      rw [step, e, map_cons, sum_cons, mul_zero, size_zero, empty_edge _ mp]
      change -1 + (1+(S.map val).sum) = 0
      rw [eq,map_const',sum_replicate,smul_zero]; ring
    · intro h₂
      have nonpos : ((cuts F).map val).sum ≤ ((cuts F).map (fun _ => (0:ℚ))).sum := by
        apply sum_map_le_sum_map
        intro q hq
        have c := remain F q hq
        have v := (cut_spec F).2 q hq
        have s := components q.2
        have e := ih q.2 (by change size q.2 < size F; omega) (by omega) (by omega)
        rcases (show q.2.card = 1 ∨ 2 ≤ q.2.card by omega) with u | u
        · exact (e.1 u).le
        · exact (e.2 u).trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
      rw [map_const',sum_replicate,smul_zero] at nonpos
      rw [le_div_iff₀ np, mul_comm, step]
      exact add_le_of_nonpos_right nonpos

end Bonsai.Stem
