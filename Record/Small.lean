module

public import Record.Height
public import Record.Broom.PathTest

/-! Small-order calibration for arbitrary forests, not a fixed height. -/

@[expose] public section
namespace Bonsai.Small
open Multiset Stem Moves
variable {h n : ℕ}

theorem bare_positive {F : Forest h} (t : Bare F n) : SchurPositive F := by
  intro l p
  rw [bare_order t] at p
  rw [schur, bare_equal t]
  change 0 ≤ schur (path n) l
  rw [path_test _ _ p]
  split <;> norm_num

theorem discrete (F : Forest (h+1)) (e : size F = F.card) : F = F.card • leaf h := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons x A ih =>
    let T : Forest h := x
    rw [← singleton_add] at e ⊢
    change size (root T + A) = ((root T)+A).card at e
    rw [size_add, size_root, card_add, show (root T).card = 1 by exact card_singleton _] at e
    have c := components A
    have et : T = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((components T).trans (by omega)))
    change root T + A = (root T + A).card • leaf h
    rw [card_add, show (root T).card = 1 by exact card_singleton _, add_smul, one_smul,
      ← ih (by omega), et]
    rfl

theorem bare_short (F : Forest h) (b : size F ≤ 1) : Bare F (size F) := by
  cases h with
  | zero => rw [void F, size_zero]; exact .empty
  | succ h =>
    have c := components F
    have e : size F = F.card := by
      by_cases x : F.card = 0
      · rw [card_eq_zero.mp x,size_zero,card_zero]
      omega
    rw [e, discrete F e]
    have p : F.card = 0 ∨ F.card = 1 := by omega
    rcases p with p|p
    · rw [p,zero_smul]; exact .empty
    · rw [p,one_smul]; exact .next .empty

theorem star_positive (h k : ℕ) : SchurPositive (root (k • leaf h)) := by
  induction h with
  | zero => exact Brooms.sufficient 0 k (Brooms.star_safe k)
  | succ h ih =>
    have e := (lift_positive _).mpr ih
    rwa [lift_root,lift_leaves] at e

theorem tiny_root (F : Forest h) (bd : size F ≤ 2) : SchurPositive (root F) := by
  cases h with
  | zero => rw [void F]; exact bare_positive (.next .empty)
  | succ h =>
    by_cases q : F.card = size F
    · rw [discrete F q.symm]
      exact star_positive _ _
    have := components F
    have z : F.card ≠ 0 := by
      intro u
      rw [card_eq_zero.mp u, size_zero,card_zero] at q
      exact q rfl
    obtain ⟨t,et⟩ := card_eq_one.mp (show F.card = 1 by omega)
    let T : Forest h := t
    have e : F = root T := et
    rw [e,size_root] at bd
    rw [e]
    exact bare_positive (.next (.next (bare_short T (by omega))))

theorem through_three (F : Forest h) (bd : size F ≤ 3) : SchurPositive F := by
  cases h with
  | zero => rw [void F]; exact bare_positive .empty
  | succ h =>
    induction F using WellFounded.induction (measure (size (h := h+1))).wf with
    | h F ih =>
      by_cases e : (0 : Forest h) ∈ F
      · obtain ⟨T,et⟩ := exists_cons_of_mem e
        rw [← singleton_add, add_comm] at et
        change F = T + leaf h at et
        rw [et,size_add,size_leaf] at bd
        have small : size (h := h+1) T < size F := by rw [et,size_add,size_leaf]; omega
        rw [et]
        exact leaf_positive (ih _ small (by omega))
      have c : F.card * 2 ≤ size F := by
        rw [size]
        have d : (F.map (fun _ => (2:ℕ))).sum = F.card * 2 := by simp [map_const']
        apply d.ge.trans
        apply sum_map_le_sum_map
        intro t ht
        let T : Forest h := t
        have pos : T.card ≠ 0 := by
          intro z
          have t' : T ∈ F := ht
          rw [card_eq_zero.mp z] at t'
          exact e t'
        have := components T
        change 2 ≤ size T+1
        omega
      rcases (show F.card = 0 ∨ F.card = 1 by omega) with u|u
      · rw [card_eq_zero.mp u]; exact bare_positive .empty
      obtain ⟨t,et⟩ := card_eq_one.mp u
      let T : Forest h := t
      change F = root T at et
      rw [et,size_root] at bd
      rw [et]
      exact tiny_root T (by omega)

end Bonsai.Small
