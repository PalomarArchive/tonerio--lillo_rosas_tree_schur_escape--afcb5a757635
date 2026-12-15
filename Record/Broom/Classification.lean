module

public import Record.Broom.Cone

/-! Classification and explicit negative witnesses. -/

@[expose] public section
namespace Bonsai.Brooms
open Moves Stem

theorem odd_witness (t r : ℕ) :
    schur (broom (t+2) (2*(r+1)+1)) ((t+2) :: List.replicate (2*(r+1)+1) 1) < 0 := by
  have h := odd_bad t r
  rw [H, zero_add, hval, C] at h
  rw [row_witness (t+1)]
  exact neg_of_mul_neg_right h (scale_pos _ _).le

theorem even_witness (t r : ℕ) (h : J (t+1) 0 (2*r) < 0) :
    schur (broom (t+2) (2*r+2)) ((t+2) :: 2 :: List.replicate (2*r) 1) < 0 := by
  rw [J, zero_add, qval, C] at h
  rw [elbow_witness]
  exact neg_of_mul_neg_right h (scale_pos _ _).le

theorem witness (m k : ℕ) (hm : 1 ≤ m)
    (h : ¬(k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k))) :
    PartitionOf (m+k) (obstruction m k) ∧ row (obstruction m k) 1 ≤ 2 ∧
      schur (broom m k) (obstruction m k) < 0 := by
  obtain ⟨t,rfl⟩ : ∃ t, m = t+2 := ⟨m-2, by omega⟩
  obtain ⟨u,rfl | rfl⟩ := split_two k
  · have e : Even (2*u) := ⟨u,by omega⟩
    have p : 0 < u := by omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    have ht : t = 0 → r < 3 := by
      intro eq
      by_contra hr
      exact h (.inr (.inr ⟨by omega, e, by omega⟩))
    rw [obstruction, ite_eq_left e, show 2*(r+1) = 2*r+2 by omega, Nat.add_sub_cancel]
    refine ⟨?_, le_rfl, even_witness t r ?_⟩
    · simp [PartitionOf, List.pairwise_cons, List.sum_replicate]
      omega
    · cases t with
      | zero =>
        rw [J₂e]
        exact sub_neg.mpr (by exact_mod_cast (ht rfl))
      | succ t => exact even_bad t r
  · have e : ¬Even (2*u+1) := by rw [Nat.even_iff]; omega
    have p : 0 < u := by omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [obstruction, ite_eq_right e]
    refine ⟨?_, ?_, odd_witness t r⟩
    · simp [PartitionOf, List.pairwise_cons, List.sum_replicate]
    · rw [List.replicate_succ]; exact (by decide : 1 ≤ 2)

theorem positive (m k : ℕ) (hm : 1 ≤ m)
    (h : k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k)) : SchurPositive (broom m k) := by
  rcases h with h|rfl|⟨rfl,e,b⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rcases Nat.eq_or_lt_of_le h with rfl|h
    · exact sufficient t 1 (fun _ a b _ _ => C_leaf t a b)
    · rw [show k = 0 by omega]
      exact sufficient t 0 (fun _ a b _ _ => C_zero t a b)
  · exact sufficient 0 k (star_safe k)
  · exact sufficient 1 k (planted_safe k e b)

theorem criterion (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔ k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k) := by
  refine ⟨fun pos => ?_, positive m k hm⟩
  by_contra h
  have v := witness m k hm h
  exact (not_lt_of_ge (pos _ (by rw [broom_size]; exact v.1))) v.2.2

theorem thin (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔
      ∀ l, PartitionOf (m+k) l → row l 1 ≤ 2 → 0 ≤ schur (broom m k) l := by
  constructor
  · intro p l hl _
    exact p l (by rw [broom_size]; exact hl)
  · intro p
    apply (criterion m k hm).mpr
    by_contra h
    have v := witness m k hm h
    exact not_lt_of_ge (p _ v.1 v.2.1) v.2.2

end Bonsai.Brooms
