module

public import Record.Broom.Moves

/-! Murnaghan–Nakayama in ordered Frobenius coordinates. We do not sort
post-move coordinates; a permutation acts by its sign. -/

@[expose] public section
noncomputable section
namespace Bonsai.Moves
open Multiset
variable {d h : ℕ}

abbrev Spectrum := (r : ℕ) → Vec r → Vec r → ℚ

def spectrum (F : Forest h) : Spectrum := fun _ a b => R F (χ a b)

def action (k : ℕ) (f : Spectrum) (a b : Vec (d+1)) : ℚ :=
  (∑ i, if k ≤ a i then f _ (lower a i k) b else 0) +
  (∑ j, if k ≤ b j then (-1 : ℚ)^(k-1) * f _ a (lower b j k) else 0) +
  ∑ j, ∑ i, if k = a i + b j + 1 then sign i j b * f _ (dropAt a i) (dropAt b j) else 0

private theorem elementary (k : ℕ) (a b : Vec (d+1)) (j : Fin (d+1)) (μ : List ℕ)
    (pos : ∀ w ∈ μ, 0 < w) :
    distribute μ (fun s => (-1 : ℚ)^(k-1) * minor a b (s.1, raise s.2 j k)) =
    (if k ≤ b j then (-1 : ℚ)^(k-1) * χ a (lower b j k) μ else 0) +
      ∑ i, if k = a i + b j + 1 then sign i j b * χ (dropAt a i) (dropAt b j) μ else 0 := by
  by_cases hj : k ≤ b j
  · simp only [moveY a b j k _ hj, dist_mul, χ, hj, ↓reduceIte,
      show ∀ i, k ≠ a i + b j + 1 by intro; omega, Finset.sum_const_zero, add_zero]
  · simp only [cross a b j k _ (Nat.lt_of_not_ge hj), hj, ↓reduceIte, zero_add]
    rw [dist_sum μ _ (fun i s => sign i j b * link i j k (a i + b j + 1)
      (minor (dropAt a i) (dropAt b j)) s)]
    apply Finset.sum_congr rfl
    intro i _
    rw [dist_mul, contract _ _ _ _ _ pos, mul_ite, mul_zero]
    rfl

/-- Each summand is one border-strip move, including its sign. -/
theorem border (k : ℕ) (a b : Vec (d+1)) (μ : List ℕ) (pos : ∀ w ∈ μ, 0 < w) :
    χ a b (k :: μ) = action k (fun _ u v => χ u v μ) a b := by
  rw [χ, distribute, dist_sum μ _ (fun i s => minor a b (raise s.1 i k, s.2) +
    (-1 : ℚ)^(k-1) * minor a b (s.1, raise s.2 i k)), action, add_assoc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dist_add μ (fun s => minor a b (raise s.1 i k, s.2))
    (fun s => (-1 : ℚ)^(k-1) * minor a b (s.1, raise s.2 i k)), elementary _ _ _ _ _ pos]
  simp only [moveX, dist_if, χ]

theorem R_congr (F : Forest h) {f g : List ℕ → ℚ}
    (e : ∀ μ, (∀ w ∈ μ, 0 < w) → f μ = g μ) : R F f = R F g := by
  apply mul_left_cancel₀ (show ((size F).factorial:ℚ) ≠ 0 by positivity)
  rw [R, R, ← scale_words, ← scale_words]
  apply congrArg Multiset.sum
  apply map_congr rfl
  exact fun μ hμ => e μ ((words_spec F).2 μ hμ).2.2

theorem R_zero (F : Forest h) : R F (fun _ => 0) = 0 := by
  apply mul_left_cancel₀ (show ((size F).factorial:ℚ) ≠ 0 by positivity)
  rw [R, ← scale_words, map_const', sum_replicate, smul_zero, mul_zero]

theorem R_add (F : Forest h) (f g : List ℕ → ℚ) :
    R F (fun μ => f μ + g μ) = R F f + R F g := by
  apply mul_left_cancel₀ (show ((size F).factorial:ℚ) ≠ 0 by positivity)
  rw [mul_add, R, R, R, ← scale_words, ← scale_words, ← scale_words, sum_map_add]

theorem R_mul (F : Forest h) (x : ℚ) (f : List ℕ → ℚ) :
    R F (fun μ => x * f μ) = x * R F f := by
  apply mul_left_cancel₀ (show ((size F).factorial:ℚ) ≠ 0 by positivity)
  rw [mul_left_comm _ x, R, R, ← scale_words, ← scale_words, sum_map_mul_left]

theorem R_sum (F : Forest h) {α : Type} (s : Finset α) (f : α → List ℕ → ℚ) :
    R F (fun μ => ∑ i ∈ s, f i μ) = ∑ i ∈ s, R F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [R_zero]
  | @insert i S hi ih => simp only [Finset.sum_insert hi, R_add, ih]

theorem R_if (F : Forest h) (P : Prop) [Decidable P] (f : List ℕ → ℚ) :
    R F (fun μ => if P then f μ else 0) = if P then R F f else 0 := by
  by_cases h : P <;> simp [h, R_zero]

theorem cut_action (F : Forest h) (k : ℕ) (a b : Vec (d+1)) :
    R F (fun μ => χ a b (k :: μ)) = action k (spectrum F) a b := by
  rw [R_congr F (f := fun μ => χ a b (k :: μ)) (g := fun μ =>
    action k (fun _ u v => χ u v μ) a b) (border k a b)]
  unfold action spectrum
  rw [R_add, R_add]
  congr 1
  · congr 1
    · rw [R_sum _ _ (fun i μ => if k ≤ a i then χ (lower a i k) b μ else 0)]
      simp only [R_if]
    · rw [R_sum _ _ (fun j μ => if k ≤ b j then (-1 : ℚ)^(k-1) * χ a (lower b j k) μ else 0)]
      simp only [R_if, R_mul]
  · rw [R_sum _ _ (fun j μ => ∑ i, if k = a i + b j + 1 then
        sign i j b * χ (dropAt a i) (dropAt b j) μ else 0)]
    apply Finset.sum_congr rfl
    intro j _
    rw [R_sum _ _ (fun i μ => if k = a i + b j + 1 then
        sign i j b * χ (dropAt a i) (dropAt b j) μ else 0)]
    simp only [R_if, R_mul]

end Bonsai.Moves
