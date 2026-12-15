module

public import Record.Broom.Stem

/-! The path has spectrum `h_n`. Truncating the same Newton sum to the
stem gives the inhomogeneous term of the broom recurrence. -/

@[expose] public section
noncomputable section
namespace Bonsai.Stem
open Moves

/-- The row character in each degree, including degree zero. -/
def line (n : ℕ) : Spectrum
  | 0, _, _ => if n = 0 then 1 else 0
  | 1, a, b => if b 0 = 0 ∧ a 0 + 1 = n then 1 else 0
  | _+2, _, _ => 0

def atPos (i j : ℕ) : ℚ := if i = j then 1 else 0

theorem pos_sum (m j : ℕ) :
    ∑ i ∈ Finset.range m, atPos i j = if j < m then 1 else 0 := by
  simp [atPos]

theorem one_move {a b : Vec 1} {n i : ℕ} (w : weight a b = n) (hi : i < n) :
    action (n-i) (line i) a b =
    if b 0 = 0 then 1 else (-1:ℚ)^(b 0) * (atPos i 0 - atPos i (a 0+1)) := by
  simp only [weight, Fin.sum_univ_one] at w
  rw [action]
  erw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [line, lower, Function.update_self, sign, Fin.val_zero, zero_add, pow_zero, one_mul, atPos]
  by_cases hb : b 0 = 0
  · simp only [hb, ↓reduceIte, true_and]
    split_ifs <;> first | omega | norm_num
  · by_cases h : i = a 0+1
    · have e : n-i = b 0 := by omega
      have g : 0 < b 0 := by omega
      have p : (-1:ℚ)^(b 0) = -(-1:ℚ)^(b 0-1) := by
        calc
          _ = (-1:ℚ)^(b 0-1+1) := by rw [Nat.sub_add_cancel g]
          _ = _ := by rw [pow_succ]; ring
      rw [e, p]
      split_ifs <;> first | omega | ring
    · split_ifs <;> first | omega | ring

private theorem cross_bit {n i j r t : ℕ} (w : n = j+r+t+2) (hi : i < n) (q : ℚ) :
    (if n-i = j+1 then q * (if t = 0 ∧ r+1 = i then 1 else 0) else 0) =
      if t = 0 then q * atPos i (r+1) else 0 := by
  unfold atPos
  split_ifs <;> first | omega | ring

theorem two_move {a b : Vec 2} {n i : ℕ} (w : weight a b = n) (hi : i < n) :
    action (n-i) (line i) a b =
      (if b 1 = 0 then (-1:ℚ)^(b 0) * (atPos i (a 1+1) - atPos i (a 0+1)) else 0) +
      (if b 0 = 0 then (-1:ℚ)^(b 1) * (atPos i (a 0+1) - atPos i (a 1+1)) else 0) := by
  simp only [weight, Fin.sum_univ_two] at w
  rw [action]
  erw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [line, mul_zero, ite_self, zero_add,
    sign, Fin.val_zero, Fin.val_one, dropAt, Function.comp_def,
    show (0 : Fin 2).succAbove 0 = 1 by rfl, show (1 : Fin 2).succAbove 0 = 0 by rfl]
  rw [cross_bit (j := a 0+b 0) (r := a 1) (t := b 1) (by omega) hi,
    cross_bit (j := a 1+b 0) (r := a 0) (t := b 1) (by omega) hi,
    cross_bit (j := a 0+b 1) (r := a 1) (t := b 0) (by omega) hi,
    cross_bit (j := a 1+b 1) (r := a 0) (t := b 0) (by omega) hi]
  split_ifs <;> ring

theorem many_move {d : ℕ} (a b : Vec (d+3)) (k i : ℕ) :
    action k (line i) a b = 0 := by simp [action, line]

/-- Sum the paths of lengths `0,...,m-1`. -/
def source (n m : ℕ) {d : ℕ} (a b : Vec (d+1)) :=
  ∑ i ∈ Finset.range m, action (n-i) (line i) a b

theorem source₁ {a b : Vec 1} {n m : ℕ} (w : weight a b = n) (hm : 0 < m) (le : m ≤ n) :
    source n m a b = if b 0 = 0 then (m:ℚ) else
      if m ≤ a 0+1 then (-1:ℚ)^(b 0) else 0 := by
  unfold source
  rw [Finset.sum_congr rfl (fun i hi => one_move w (lt_of_lt_of_le (Finset.mem_range.mp hi) le))]
  by_cases z : b 0 = 0
  · simp [z]
  · simp only [z, ↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib, pos_sum, hm]
    split_ifs <;> first | omega | ring

private theorem difference (m x y : ℕ) (z : ℚ) :
    (∑ i ∈ Finset.range m, z * (atPos i x - atPos i y)) =
      z * ((if x < m then 1 else 0) - (if y < m then 1 else 0)) := by
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, pos_sum, pos_sum]

theorem source₂ {a b : Vec 2} {n m : ℕ} (w : weight a b = n) (le : m ≤ n) :
    source n m a b =
      (if b 1 = 0 then (-1:ℚ)^(b 0) *
        ((if a 1+1 < m then 1 else 0) - (if a 0+1 < m then 1 else 0)) else 0) +
      (if b 0 = 0 then (-1:ℚ)^(b 1) *
        ((if a 0+1 < m then 1 else 0) - (if a 1+1 < m then 1 else 0)) else 0) := by
  unfold source
  rw [Finset.sum_congr rfl (fun i hi => two_move w (lt_of_lt_of_le (Finset.mem_range.mp hi) le)),
    Finset.sum_add_distrib]
  by_cases p : b 1 = 0 <;> by_cases q : b 0 = 0 <;> simp only [p,q,↓reduceIte,
    difference, Finset.sum_const_zero]

theorem source_many {d : ℕ} (a b : Vec (d+3)) (m n : ℕ) : source n m a b = 0 := by
  simp [source, many_move]

theorem path_spectrum (n : ℕ) : spectrum (path n) = line n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    funext d a b
    by_cases w : weight a b = n
    · cases d with
      | zero =>
        simp [weight] at w
        subst n
        simp [line, spectrum, R, law, χ, distribute, minor, Matrix.det_isEmpty]
      | succ d =>
        have hn : 0 < n := by unfold weight at w; omega
        have step : (n:ℚ) * spectrum (path n) _ a b = source n n a b := by
          rw [spectrum, path_step _ hn, source]
          apply Finset.sum_congr rfl
          intro i h
          rw [cut_action, ih i (Finset.mem_range.mp h)]
        apply mul_left_cancel₀ (show (n:ℚ) ≠ 0 by positivity)
        rw [step]
        match d with
        | 0 =>
          rw [source₁ w hn le_rfl, line]
          erw [weight, Fin.sum_univ_one, Fin.sum_univ_one] at w
          split_ifs <;> first | omega | ring
        | 1 =>
          rw [source₂ w le_rfl, line]
          erw [weight, Fin.sum_univ_two, Fin.sum_univ_two] at w
          simp [show a 0+1 < n by omega, show a 1+1 < n by omega]
        | d+2 => rw [source_many, line, mul_zero]
    · rw [wrong_size _ _ _ (by rwa [size_path])]
      match d with
      | 0 => simp [weight] at w; simp [line, Ne.symm w]
      | 1 =>
        simp only [weight, Fin.sum_univ_one] at w
        rw [line]
        split <;> first | omega | rfl
      | d+2 => rfl

end Bonsai.Stem
