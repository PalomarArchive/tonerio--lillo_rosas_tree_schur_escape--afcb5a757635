module

public import Record.Shapes

/-! Counting the windows is independent of the Schur calculation. The
universal inequalities do not depend on this enumeration. -/

@[expose] public section
namespace Bonsai.Inventory

/-- Choose the first part, then use it as a cap for the tail. -/
def lists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | t+1, n, cap => if n = 0 then [[]] else
      (List.range (min n cap)).flatMap fun i =>
        (lists t (n-(i+1)) (i+1)).map ((i+1) :: ·)

theorem unique (t n cap : ℕ) : (lists t n cap).Nodup := by
  induction t generalizing n cap with
  | zero => rw [lists]; split <;> simp
  | succ t ih =>
    rw [lists]
    split
    · simp
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (ih _ _).map (fun _ _ h => (List.cons_inj_right _).mp h)
    · apply List.Pairwise.imp _ List.nodup_range
      intro i j h
      apply List.disjoint_left.mpr
      intro a ha hb
      obtain ⟨u,_,hu⟩ := List.mem_map.mp ha
      obtain ⟨v,_,hv⟩ := List.mem_map.mp hb
      have e : i+1 = j+1 := (List.cons.inj (hu.trans hv.symm)).1
      exact h (Nat.succ.inj e)

theorem spec (t n cap : ℕ) (l : List ℕ) :
    l ∈ lists t n cap ↔ PartitionOf n l ∧ l.length ≤ t ∧ ∀ a ∈ l, a ≤ cap := by
  induction t generalizing n cap l with
  | zero =>
    cases l with
    | nil => simp [lists, PartitionOf, eq_comm]
    | cons a l => rw [lists]; split <;> simp
  | succ t ih =>
    cases l with
    | nil =>
      rw [lists]
      split
      · subst n; simp [PartitionOf]
      · rename_i h; simp [PartitionOf, Ne.symm h]
    | cons a l =>
      rw [lists]
      split
      · subst n
        simp only [List.mem_singleton, List.cons_ne_nil, PartitionOf, List.sum_cons,
          List.forall_mem_cons]
        refine ⟨False.elim, fun ⟨⟨e,_,p,_⟩,_⟩ => ?_⟩
        omega
      · simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq, ih,
          PartitionOf, List.sum_cons, List.pairwise_cons, List.forall_mem_cons, List.length_cons]
        constructor
        · rintro ⟨i, hi, s, ⟨⟨e,p,g⟩,q,z⟩, rfl, rfl⟩
          exact ⟨⟨by omega, ⟨z,p⟩, by omega, g⟩, by omega, by omega,
            fun j hj => (z j hj).trans (by omega)⟩
        · rintro ⟨⟨e,⟨z,p⟩,g,w⟩,q,r,_⟩
          cases a with
          | zero => omega
          | succ a => exact ⟨a,by omega,l,⟨⟨by omega,p,w⟩,by omega,z⟩,rfl,rfl⟩

theorem complete (n : ℕ) (l : List ℕ) : l ∈ lists n n n ↔ PartitionOf n l := by
  rw [spec]
  exact ⟨And.left, fun p => ⟨p, (List.length_le_sum_of_one_le l p.2.2).trans p.1.le,
    fun _ h => (List.le_sum_of_mem h).trans p.1.le⟩⟩

def window (n j : ℕ) := (lists n n n).filter fun l => row l j ≤ 2

theorem count (n j : ℕ) : {l | PartitionOf n l ∧ row l j ≤ 2}.ncard = (window n j).length := by
  have eq : {l | PartitionOf n l ∧ row l j ≤ 2} = ((window n j).toFinset : Set (List ℕ)) := by
    ext l
    simp [window, complete]
  rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
  exact (unique n n n).filter _

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 60000 in
theorem counts : (window 25 1).length = 157 ∧ (window 25 2).length = 597 := by decide +kernel

end Bonsai.Inventory
