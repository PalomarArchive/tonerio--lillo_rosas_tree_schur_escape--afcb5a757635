module

public import Record.Broom.Support

/-! When the stem is at least as long as the core, a cut reaching a two-row
target on the first-row boundary can only remove boxes of its second row. -/

@[expose] public section
noncomputable section
namespace Bonsai.Stem
open Multiset Moves
variable {h m : ℕ}

/-- Coefficient at `(m,k)` with `k` allowed to be zero. -/
def edge (m k : ℕ) (T : Forest h) : ℚ :=
  if k = 0 then spectrum T 1 ![m-1] ![0]
  else if k = 1 then spectrum T 1 ![m-1] ![1]
  else spectrum T 2 ![m-1,k-2] ![1,0]

theorem edge_eq (T : Forest h) (k : ℕ) (hk : 0 < k) (le : k ≤ m) :
    edge m k T = schur T [m,k] := by
  match k with
  | 0 => omega
  | 1 =>
    obtain ⟨a,rfl⟩ : ∃ a, m = a+1 := ⟨m-1, by omega⟩
    rw [edge, ite_eq_right (by decide), ite_eq_left rfl, Nat.succ_sub_one]
    exact (row_witness a 1 T).symm
  | k+2 =>
    have r : rank [m,k+2] = 2 := by simp [rank, diagonal, show 0 < m by omega]
    have a : arms 2 [m,k+2] = ![m-1,k] := by funext i; fin_cases i <;> simp [arms, row]
    have b : legs 2 [m,k+2] = ![1,0] := by
      funext i
      fin_cases i <;> simp [legs, column, show 0 < m by omega, show 1 < m by omega]
    change _ = spectrum T (rank [m,k+2]) (arms _ _) (legs _ _)
    rw [r,a,b,edge,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel]

private theorem adjust (a b j : ℕ) : lower ![a,b] 1 j = ![a,b-j] := by
  funext i; fin_cases i <;> simp [lower]

private theorem lose (a b : ℕ) : dropAt (d := 1) ![a,b] 1 = ![a] := by
  funext i; fin_cases i; rfl

private theorem higher (F : Forest h) (k j : ℕ) (le : k+2 ≤ m) (hj : 0 < j) :
    spectrum (plant m F) 2 (lower ![m-1,k] 0 j) ![1,0] = 0 := by
  apply support F (by omega)
  intro i
  fin_cases i <;> simp [lower] <;> omega

private theorem lost (F : Forest h) (k : ℕ) (le : k+2 ≤ m) (i : Fin 2) :
    spectrum (plant m F) 1 (dropAt ![m-1,k] 0) (dropAt ![1,0] i) = 0 := by
  apply support F (by omega)
  intro t; fin_cases t
  change k+1 < m
  omega

private theorem last_two (F : Forest h) (k j : ℕ) (le : k+2 ≤ m)
    (hj : 0 < j) (bd : j ≤ k+2) :
    action j (spectrum (plant m F)) ![m-1,k] ![1,0] = edge m (k+2-j) (plant m F) := by
  have duplicate : spectrum (plant m F) 2 ![m-1,k] (lower ![1,0] 0 j) = 0 := by
    apply repeat_right _ _ _ (i := 0) (j := 1) (by decide)
    simp [lower]; omega
  rw [action]
  erw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [higher F _ _ le hj, lost F _ le, duplicate, adjust, lose,
    Matrix.cons_val_zero, Matrix.cons_val_one, show ¬j ≤ 0 by omega, ↓reduceIte, mul_zero,
    ite_self, zero_add, add_zero, sign, Fin.val_zero, Fin.val_one]
  have l : spectrum (plant m F) 1 (dropAt ![m-1,k] 0) ![1] = 0 := lost F k le 1
  have r : dropAt (d := 1) ![1,0] 0 = ![0] := by funext i; fin_cases i; rfl
  simp only [l, r, mul_zero, ite_self, zero_add]
  unfold edge
  rcases lt_or_ge k j with q|q
  · rcases (show j = k+1 ∨ j = k+2 by omega) with rfl|rfl <;>
      simp [show k+2-(k+1) = 1 by omega]
  · simp [q, show j ≠ k+1 by omega, show j ≠ k+1+1 by omega, show k+2-j ≠ 0 by omega,
      show k+2-j ≠ 1 by omega, show k+2-j-2 = k-j by omega]

private theorem last_one (F : Forest h) (hm : 0 < m) :
    action 1 (spectrum (plant m F)) ![m-1] ![1] = edge m 0 (plant m F) := by
  have first : (if 1 ≤ m-1 then spectrum (plant m F) 1 (lower ![m-1] 0 1) ![1] else 0) = 0 := by
    split
    · apply support F hm
      intro i; fin_cases i; simp [lower]; omega
    · rfl
  have e : lower ![1] 0 1 = ![0] := by funext i; fin_cases i; rfl
  rw [action]
  erw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, e, edge, le_refl, ↓reduceIte,
    show 1 ≠ m-1+1+1 by omega, Nat.sub_self, pow_zero, one_mul, add_zero]
  erw [first, zero_add]

private theorem edge_rule (F : Forest h) (hm : 0 < m) (k : ℕ)
    (r : ℕ) (a b : Vec (r+1)) (sz : size F = k)
    (test : ∀ T : Forest (h+m), edge m k T = spectrum T _ a b)
    (base : source (m+k) m a b = -1)
    (step : ∀ (G : Forest h) j, 0 < j → j ≤ k →
      action j (spectrum (plant m G)) a b = edge m (k-j) (plant m G)) :
    ((m+k:ℕ):ℚ) * edge m k (plant m F) = -1 +
    ((cuts F).map fun q => edge m (size q.2) (plant m q.2)).sum := by
  have t := stem_rule F hm a b
  rw [sz, base] at t
  rw [test, t]
  congr 1
  apply congrArg Multiset.sum
  apply map_congr rfl
  intro q hq
  have v := (cut_spec F).2 q hq
  rw [step _ _ v.1 (by omega), show k-q.1 = size q.2 by omega]

theorem edge_recurrence (F : Forest h) (p : 0 < size F) (le : size F ≤ m) :
    ((m+size F:ℕ):ℚ) * edge m (size F) (plant m F) = -1 +
    ((cuts F).map fun q => edge m (size q.2) (plant m q.2)).sum := by
  generalize sz : size F = k at *
  have hm : 0 < m := by omega
  match k with
  | 0 => omega
  | 1 =>
    refine edge_rule F hm 1 0 ![m-1] ![1] sz (fun _ => rfl) ?_ ?_
    · rw [source₁ (by simp [weight]; omega) hm (by omega)]
      simp [Nat.sub_add_cancel hm]
    · intro G j hj bd
      rw [show j = 1 by omega]
      exact last_one G hm
  | k+2 =>
    refine edge_rule F hm (k+2) 1 ![m-1,k] ![1,0] sz ?_ ?_ (fun G j => last_two G k j le)
    · intro T; simp [edge]
    · rw [source₂ (by simp [weight, Fin.sum_univ_two]; omega) (by omega)]
      simp [show k+1 < m by omega, Nat.sub_add_cancel hm]

end Bonsai.Stem
