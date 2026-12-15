module

public import Record.Broom.LongStem
public import Record.Broom.Repair

/-! Raising a height bound adds no vertex and changes no record test. -/

@[expose] public section
namespace Bonsai
open Multiset
variable {h : ℕ}

@[simp] theorem lift_zero : liftHeight (0 : Forest h) = 0 := by cases h <;> simp [liftHeight]

theorem lift_add (F G : Forest h) : liftHeight (F+G) = liftHeight F + liftHeight G := by
  cases h <;> simp [liftHeight]

@[simp] theorem lift_root (F : Forest h) : liftHeight (root F) = root (liftHeight F) := by
  rw [liftHeight]
  exact map_singleton _ _

@[simp] theorem lift_size (F : Forest h) : size (liftHeight F) = size F := by
  induction h with
  | zero => simp [Stem.void F]
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t A q =>
      let T : Forest h := t
      rw [← singleton_add]
      change size (liftHeight (root T + A)) = size (root T + A)
      rw [lift_add, lift_root, size_add, size_add, size_root, size_root, ih, q]

theorem lift_cuts (F : Forest h) :
    cuts (liftHeight F) = (cuts F).map fun q => (q.1, liftHeight q.2) := by
  induction h with
  | zero => rw [Stem.void F]; simp
  | succ h ih =>
    induction F using Multiset.induction_on with
    | empty => simp
    | cons t A q =>
      let T : Forest h := t
      rw [← singleton_add]
      change cuts (liftHeight (root T + A)) = (cuts (root T + A)).map _
      rw [lift_add, lift_root, cuts_add, cuts_add, cuts_root, cuts_root, ih, q, lift_size]
      simp only [map_cons, Multiset.map_add, map_map, Function.comp_def, beside]
      rw [lift_add, lift_zero]
      congr 1
      · congr 1
        apply map_congr rfl
        intro u _
        rw [lift_add, lift_root]
      · apply map_congr rfl
        intro u _
        rw [lift_add, lift_root]

theorem lift_law (F : Forest h) (f : List ℕ → ℚ) : R (liftHeight F) f = R F f := by
  suffices ∀ n (T : Forest h) (g : List ℕ → ℚ),
      law n (liftHeight T) g = law n T g by rw [R, R, lift_size, this]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T g
    cases n with
    | zero => rw [law, law]
    | succ n =>
      rw [law, law, lift_cuts, map_map]
      congr 2
      apply map_congr rfl
      intro q _
      exact ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _)) q.2 _

theorem lift_positive (F : Forest h) : SchurPositive (liftHeight F) ↔ SchurPositive F := by
  simp only [SchurPositive, lift_size, schur, lift_law]

theorem lift_leaves (h k : ℕ) : liftHeight (k • leaf h) = k • leaf (h+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, lift_add, ih, succ_nsmul, show leaf h = root (0 : Forest h) by rfl,
      lift_root, lift_zero]
    rfl

theorem fork_repair : SchurPositive (T4 + leaf 5) := by
  have e := Brooms.repaired 2 1 (.inl ⟨rfl,rfl⟩)
  have t := (lift_positive _).mpr ((lift_positive _).mpr ((lift_positive _).mpr e))
  rw [pad, one_smul, broom, plant, plant, plant, lift_add, lift_add, lift_add,
    lift_root, lift_root, lift_root, lift_root, lift_root, lift_root, lift_leaves,
    lift_leaves, lift_leaves] at t
  simpa only [leaf, lift_root, lift_zero, T4] using t

end Bonsai
