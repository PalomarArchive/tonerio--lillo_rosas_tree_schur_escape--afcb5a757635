module

public import Record.Broom.Model
public import Record.Broom.Coordinates
public import Record.Families

/-! Split the stem cuts, which leave paths, from the `k` identical leaf cuts. -/

@[expose] public section
noncomputable section
namespace Bonsai.Stem
open Multiset Moves
variable {h n : ℕ}

/-- Paths at an arbitrary height bound, including the empty forest. -/
inductive Bare : {h : ℕ} → Forest h → ℕ → Prop
  | empty {h : ℕ} : Bare (0 : Forest h) 0
  | next {h : ℕ} {F : Forest h} {n : ℕ} : Bare F n → Bare (root F) (n+1)

theorem bare_path (n : ℕ) : Bare (path n) n := by
  induction n with
  | zero => exact .empty
  | succ n ih => exact .next ih

theorem bare_order {F : Forest h} (b : Bare F n) : size F = n := by
  induction b <;> simp_all

@[simp] theorem plant_size (m : ℕ) (F : Forest h) : size (plant m F) = m + size F := by
  induction m with
  | zero => simp [plant]
  | succ m ih => rw [plant, size_root, ih]; omega

@[simp] theorem broom_size (m k : ℕ) : size (broom m k) = m+k := by simp [broom]

theorem no_leaves (m : ℕ) : Bare (broom m 0) m := by
  induction m with
  | zero => rw [broom, plant, zero_smul]; exact .empty
  | succ _ ih => exact .next ih

theorem one_leaf (m : ℕ) : Bare (broom m 1) (m+1) := by
  induction m with
  | zero => rw [broom, plant, one_smul]; exact .next .empty
  | succ _ ih => exact .next ih

theorem bare_sum {F : Forest h} (b : Bare F n) (f : ℕ × Forest h → ℚ) (g : ℕ → ℕ → ℚ)
    (agree : ∀ (j i : ℕ) (T : Forest h), 0 < j → j+i = n → Bare T i → f (j,T) = g j i) :
    ((cuts F).map f).sum = ∑ i ∈ Finset.range n, g (n-i) i := by
  induction b generalizing g with
  | empty => simp
  | @next h F n b ih =>
    rw [cuts_root, map_cons, sum_cons, bare_order b, map_map,
      agree _ _ _ (by omega) (by omega) .empty, Finset.sum_range_succ', Nat.sub_zero, add_comm]
    simp only [Nat.succ_sub_succ_eq_sub]
    apply congrArg (· + g (n+1) 0)
    apply ih _ (fun j i => g j (i+1))
    intro j i T hj e t
    exact agree j (i+1) (root T) hj (by omega) (.next t)

theorem bare_equal {F : Forest h} (b : Bare F n) (f : List ℕ → ℚ) :
    R F f = R (path n) f := by
  induction n using Nat.strong_induction_on generalizing h f with
  | ind n ih =>
    cases n with
    | zero => simp [R, bare_order b, law]
    | succ n =>
      have formula {r} {T : Forest r} (t : Bare T (n+1)) :
          ((n+1:ℕ) : ℚ) * R T f =
          ∑ i ∈ Finset.range (n+1), R (path i) (fun μ => f ((n+1-i) :: μ)) := by
        have q := prune T (show 0 < size T by rw [bare_order t]; omega) f
        rw [bare_order t] at q
        rw [q]
        apply bare_sum t _ (fun j i => R (path i) (fun μ => f (j::μ)))
        intro j i U hj e u
        exact ih i (by omega) u _
      exact mul_left_cancel₀ (show ((n+1:ℕ) : ℚ) ≠ 0 by positivity)
        ((formula b).trans (formula (bare_path _)).symm)

theorem path_step (n : ℕ) (hn : 0 < n) (f : List ℕ → ℚ) :
    (n : ℚ) * R (path n) f =
      ∑ i ∈ Finset.range n, R (path i) (fun μ => f ((n-i) :: μ)) := by
  have u := prune (path n) (by simpa using hn) f
  rw [size_path] at u
  rw [u]
  apply bare_sum (bare_path n) _ (fun j i => R (path i) (fun μ => f (j :: μ)))
  intro j i U _ _ t
  exact bare_equal t _

theorem plant_sum (m : ℕ) (F : Forest h) (f : ℕ × Forest (h+m) → ℚ) (g : ℕ → ℕ → ℚ)
    (agree : ∀ (j i : ℕ) (T : Forest (h+m)), Bare T i → f (j,T) = g j i) :
    ((cuts (plant m F)).map f).sum =
      (∑ i ∈ Finset.range m, g (m+size F-i) i) +
      ((cuts F).map fun q => f (q.1, plant m q.2)).sum := by
  induction m generalizing g with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add (_:ℚ)]
    rfl
  | succ m ih =>
    rw [plant, cuts_root, map_cons, sum_cons, map_map, plant_size, agree _ _ _ .empty]
    have e := ih (fun q => f (q.1, root q.2)) (fun j i => g j (i+1))
      (fun j i T b => agree _ _ _ (.next b))
    simp only [Function.comp_def]
    erw [e]
    rw [Finset.sum_range_succ', Nat.sub_zero, Nat.succ_add m (size F)]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.succ_eq_add_one, plant]
    ac_rfl

theorem plant_step (m : ℕ) (F : Forest h) (hm : 0 < m) (f : List ℕ → ℚ) :
    ((m+size F:ℕ):ℚ) * R (plant m F) f =
      (∑ i ∈ Finset.range m, R (path i) (fun μ => f ((m+size F-i)::μ))) +
      ((cuts F).map fun q => R (plant m q.2) (fun μ => f (q.1::μ))).sum := by
  have e := prune (plant m F) (by rw [plant_size]; omega) f
  rw [plant_size] at e
  rw [e]
  apply plant_sum m F _ (fun j i => R (path i) (fun μ => f (j::μ)))
  intro j i T t
  exact bare_equal t _

theorem broom_step (m k : ℕ) (hm : 0 < m) (f : List ℕ → ℚ) :
    ((m+k:ℕ):ℚ) * R (broom m k) f =
      (∑ i ∈ Finset.range m, R (path i) (fun μ => f ((m+k-i)::μ))) +
      (k:ℚ) * R (broom m (k-1)) (fun μ => f (1::μ)) := by
  have v := plant_step m (k • leaf 0) hm f
  rw [Family.cuts_leaves, map_nsmul, sum_nsmul, map_singleton, sum_singleton,
    nsmul_eq_mul, size_smul, size_leaf, mul_one] at v
  exact v

end Bonsai.Stem
