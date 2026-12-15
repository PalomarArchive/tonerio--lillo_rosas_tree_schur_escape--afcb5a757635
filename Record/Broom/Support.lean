module

public import Record.Broom.Paths

/-! The first possible row of a tree above a prescribed stem. -/

@[expose] public section
noncomputable section
namespace Bonsai.Stem
open Multiset Moves
variable {h d m : ℕ}

theorem stem_rule (F : Forest h) (hm : 0 < m) (a b : Vec (d+1)) :
    ((m+size F:ℕ):ℚ) * spectrum (plant m F) _ a b =
    source (m+size F) m a b +
    ((cuts F).map fun q => action q.1 (spectrum (plant m q.2)) a b).sum := by
  rw [spectrum, plant_step m F hm, source]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [cut_action, path_spectrum]
  · apply congrArg Multiset.sum
    apply map_congr rfl
    intro q _
    exact cut_action _ _ _ _

/-- The stem forces first row at least `m`. No ordering is needed on the
coordinates: all the arms must be too short for the vanishing conclusion. -/
theorem support (F : Forest h) (hm : 0 < m) (a b : Vec d) (short : ∀ i, a i+1 < m) :
    spectrum (plant m F) d a b = 0 := by
  induction F using WellFounded.induction (measure (size (h := h))).wf generalizing d with
  | h F ih =>
    by_cases w : weight a b = m+size F
    · cases d with
      | zero => simp [weight] at w; omega
      | succ d =>
        have seed : source (m+size F) m a b = 0 := by
          match d with
          | 0 =>
            rw [source₁ w hm (by omega)]
            erw [weight, Fin.sum_univ_one, Fin.sum_univ_one] at w
            have := short 0
            simp [show b 0 ≠ 0 by omega, show ¬m ≤ a 0+1 by omega]
          | 1 => rw [source₂ w (by omega)]; simp [short]
          | d+2 => exact source_many _ _ _ _
        apply mul_left_cancel₀ (show ((m+size F:ℕ):ℚ) ≠ 0 by positivity)
        rw [stem_rule _ hm, seed, zero_add, mul_zero]
        trans ((cuts F).map fun _ => (0:ℚ)).sum
        · apply congrArg Multiset.sum
          apply map_congr rfl
          intro q hq
          have hs := (cut_spec F).2 q hq
          have smaller : size q.2 < size F := by omega
          have hx (i : Fin (d+1)) : spectrum (plant m q.2) _ (lower a i q.1) b = 0 := by
            apply ih _ smaller
            intro j
            by_cases h : j = i
            · subst j; simp only [lower, Function.update_self]; have := short i; omega
            · rw [lower, Function.update_of_ne h]; exact short j
          have hy (j : Fin (d+1)) : spectrum (plant m q.2) _ a (lower b j q.1) = 0 :=
            ih _ smaller _ _ short
          have hz (i j : Fin (d+1)) :
              spectrum (plant m q.2) _ (dropAt a i) (dropAt b j) = 0 :=
            ih _ smaller _ _ (fun t => short (i.succAbove t))
          simp [action, hx,hy,hz]
        · rw [map_const', sum_replicate, smul_zero]
    · exact wrong_size _ _ _ (by rwa [plant_size])

theorem first_row (F : Forest h) (l : List ℕ) (hm : 0 < m) (p : PartitionOf (m+size F) l)
    (small : row l 0 < m) : schur (plant m F) l = 0 := by
  apply support F hm (arms (rank l) l) (legs (rank l) l)
  intro i
  have z := diag_row l i.val 0 i.isLt
  have b : row l i.val ≤ row l 0 := by
    rcases Nat.eq_zero_or_pos i.val with e|e
    · rw [e]
    · exact row_order _ p.2.1 0 i.val e (by omega)
  unfold arms
  omega

end Bonsai.Stem
