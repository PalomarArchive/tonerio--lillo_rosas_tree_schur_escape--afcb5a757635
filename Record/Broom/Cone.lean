module

public import Record.Broom.Barrier
public import Record.Leaf

/-! Positivity in arbitrary rank. The possible loss of an entire diagonal
box has positive sign and leaves strictly positive last coordinates. -/

@[expose] public section
noncomputable section
namespace Bonsai.Brooms
open Moves Stem

def Safe (t k d : ℕ) :=
  ∀ a b : Vec d, StrictAnti a → StrictAnti b → 0 ≤ C t k d a b

theorem propagate {t k d : ℕ} (ok : Safe t k (d+1))
    (base : ∀ a b : Vec d, StrictAnti a → StrictAnti b → (∀ i, 0 < a i) →
       (∀ j, 0 < b j) → 0 ≤ C t k d a b)
    (a b : Vec (d+1)) (ha : StrictAnti a) (hb : StrictAnti b)
    (free : source (t+1+(k+1)) (t+1) a b = 0) : 0 ≤ C t (k+1) (d+1) a b := by
  rw [transfer, free, mul_zero, zero_add]
  exact promote (F := broom (t+1) k) (s := scale t k) ok base a b ha hb

theorem zero_rank (t k : ℕ) : Safe t k 0 := by
  intro a b _ _
  rw [C_wrong _ _ _ _ (by simp [weight]; omega)]

theorem first_star (k : ℕ) : Safe 0 k 1 := by
  intro a b _ _
  by_cases w : weight a b = 0+1+k
  · simp only [weight, Fin.sum_univ_one] at w
    have v := star_nonneg (a 0) (b 0)
    rw [H, hval, show a 0+b 0 = k by omega, zero_add, ← vector₁ a, ← vector₁ b] at v
    exact v
  · rw [C_wrong _ _ _ _ w]

theorem star_safe (k d : ℕ) : Safe 0 k d := by
  induction k generalizing d with
  | zero => exact fun a b _ _ => C_zero 0 a b
  | succ k ih =>
    match d with
    | 0 => exact zero_rank _ _
    | 1 => exact first_star _
    | d+2 =>
      intro a b ha hb
      by_cases w : weight a b = 0+1+(k+1)
      · apply propagate (ih _) (fun x y hx hy _ _ => ih _ x y hx hy) _ _ ha hb
        cases d with
        | zero =>
          rw [source₂ w (by omega)]
          simp
        | succ d => exact source_many _ _ _ _
      · rw [C_wrong _ _ _ _ w]

theorem planted_rim (k : ℕ) (even : Even k) : Safe 1 k 1 := by
  intro a b _ _
  by_cases w : weight a b = 1+1+k
  · simp only [weight, Fin.sum_univ_one] at w
    rw [vector₁ a, vector₁ b]
    change 0 ≤ hval 1 k (a 0) (b 0)
    match e : a 0 with
    | 0 => rw [h_below _ _ _ _ (by decide)]
    | 1 =>
      have bk : b 0 = k := by omega
      rw [bk]
      rw [show hval 1 k 1 k = H 1 0 k by rw [H, zero_add]]
      obtain ⟨s,hs⟩ := even
      rw [hs, ← two_mul, H₂e]; positivity
    | u+2 =>
      have t := side_H u (b 0)
      rw [H, show u+1+b 0 = k by omega, show 1+(u+1) = u+2 by omega] at t
      exact t
  · rw [C_wrong _ _ _ _ w]

theorem planted_two (k : ℕ) (a b : Vec 2) (ha : StrictAnti a) (hb : StrictAnti b)
    (p : 7 ≤ k ∨ (0 < a 1 ∧ 0 < b 1)) : 0 ≤ C 1 k 2 a b := by
  by_cases w : weight a b = 1+1+k
  · have x := ha (show (0:Fin 2) < 1 by decide)
    have y := hb (show (0:Fin 2) < 1 by decide)
    simp only [weight, Fin.sum_univ_two] at w
    have wt : a 0+b 0+a 1+b 1 = k := by omega
    have q := barrier_bound k _ _ _ _ x.le y.le wt
    have z : barrier (a 0) (b 0) (a 1) (b 1) = 0 := by
      rcases p with h|⟨u,v⟩
      · unfold barrier; rw [ite_eq_left (by omega)]
      · exact barrier_interior _ _ _ _ u v
    rw [z, Int.cast_zero, qval, ← vector₂ a, ← vector₂ b] at q
    exact q
  · rw [C_wrong _ _ _ _ w]

/-- The whole region of rank at least three is safe at both parities. -/
theorem planted_inside (k d : ℕ) : Safe 1 k (d+3) := by
  induction k generalizing d with
  | zero => exact fun a b _ _ => C_zero 1 a b
  | succ k ih =>
    intro a b ha hb
    apply propagate (ih d) _ _ _ ha hb (source_many _ _ _ _)
    intro u v hu hv h g
    cases d with
    | zero => exact planted_two _ _ _ hu hv (.inr ⟨h 1,g 1⟩)
    | succ d => exact ih d u v hu hv

theorem planted_safe (k : ℕ) (even : Even k) (hi : 8 ≤ k) (d : ℕ) : Safe 1 k d := by
  match d with
  | 0 => exact zero_rank _ _
  | 1 => exact planted_rim k even
  | 2 => exact fun a b ha hb => planted_two k a b ha hb (.inl (by omega))
  | d+3 => exact planted_inside k d

theorem sufficient (t k : ℕ) (ok : ∀ d, Safe t k d) : SchurPositive (broom (t+1) k) := by
  intro l p
  have ⟨a,b⟩ := sorted p
  have e := ok _ _ _ a b
  exact nonneg_of_mul_nonneg_right e (scale_pos _ _)

end Bonsai.Brooms
