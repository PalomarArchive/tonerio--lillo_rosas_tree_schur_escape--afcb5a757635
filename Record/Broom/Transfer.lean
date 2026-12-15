module

public import Record.Broom.Paths

/-! The exact normalized Young-graph transfer, with no hypothesis on the
relation between the transfer and record coefficients. The stem has length
`t+1`; `k` counts the leaves outside the stem. -/

@[expose] public section
noncomputable section
namespace Bonsai.Brooms
open Moves Stem
variable {d : ℕ}

def D (t k : ℕ) : ℚ := Nat.choose (t+k) k

def scale (t k : ℕ) : ℚ := ((t+1 : ℕ):ℚ) * Nat.choose (t+1+k) k

def C (t k : ℕ) : Spectrum :=
  fun r a b => scale t k * spectrum (broom (t+1) k) r a b

theorem scale_pos (t k : ℕ) : 0 < scale t k := by
  have h : 0 < Nat.choose (t+1+k) k := Nat.choose_pos (by omega)
  unfold scale
  positivity

theorem C_wrong (t k : ℕ) (a b : Vec d) (w : weight a b ≠ t+1+k) : C t k d a b = 0 := by
  rw [C, wrong_size _ _ _ (by rwa [broom_size]), mul_zero]

theorem C_base (t : ℕ) (a b : Vec d) : C t 0 d a b = ((t:ℚ)+1) * line (t+1) d a b := by
  have s := congrFun (congrFun (congrFun (path_spectrum (t+1)) d) a) b
  rw [C, scale, ← s, spectrum, bare_equal (no_leaves (t+1))]
  simp [spectrum]

theorem C_leaf (t : ℕ) (a b : Vec d) : 0 ≤ C t 1 d a b := by
  have s := congrFun (congrFun (congrFun (path_spectrum (t+1+1)) d) a) b
  rw [C, spectrum, bare_equal (one_leaf (t+1))]
  apply mul_nonneg (scale_pos _ _).le
  change 0 ≤ spectrum (path (t+1+1)) _ _ _
  rw [s]
  match d with
  | 0 => simp [line]
  | 1 => rw [line]; split <;> norm_num
  | d+2 => exact le_rfl

theorem C_zero (t : ℕ) (a b : Vec d) : 0 ≤ C t 0 d a b := by
  rw [C_base]
  apply mul_nonneg (by positivity)
  match d with
  | 0 => simp [line]
  | 1 => rw [line]; split <;> norm_num
  | d+2 => exact le_rfl

private theorem factors (t k : ℕ) :
    scale t (k+1) = D t (k+1) * (↑(t+1+(k+1):ℕ) : ℚ) ∧
    scale t k = D t (k+1) * ((k+1:ℕ):ℚ) := by
  have e := Nat.choose_mul_succ_eq (t+1+k) (k+1)
  rw [show t+1+k+1-(k+1) = t+1 by omega] at e
  have u := Nat.add_one_mul_choose_eq (t+k) k
  unfold D scale
  constructor
  · rw [show t+(k+1) = t+1+k by omega, ← Nat.cast_mul, ← Nat.cast_mul, mul_comm (t+1)]
    exact congrArg (Nat.cast : ℕ → ℚ) e.symm
  · rw [show t+1+k = t+k+1 by omega, ← Nat.cast_mul, ← Nat.cast_mul]
    have f := Nat.choose_mul_succ_eq (t+k) k
    rw [show t+k+1-k = t+1 by omega] at f
    rw [mul_comm (t+1), ← f, mul_comm]
    exact congrArg (Nat.cast : ℕ → ℚ) u

theorem action_scale (f : Spectrum) (s : ℚ) (a b : Vec (d+1)) :
    action 1 (fun r u v => s * f r u v) a b = s * action 1 f a b := by
  simp only [action, mul_add, Finset.mul_sum, mul_ite, mul_zero]
  simp only [mul_left_comm s]

theorem transfer (t k : ℕ) (a b : Vec (d+1)) :
    C t (k+1) _ a b = D t (k+1) * source (t+1+(k+1)) (t+1) a b + action 1 (C t k) a b := by
  have stem := broom_step (t+1) (k+1) (Nat.succ_pos _) (χ a b)
  have e : (∑ i ∈ Finset.range (t+1), R (path i) (fun μ => χ a b ((t+1+(k+1)-i)::μ))) =
      source (t+1+(k+1)) (t+1) a b := by
    apply Finset.sum_congr rfl
    intro i _
    rw [cut_action, path_spectrum]
  rw [e, Nat.succ_sub_one, cut_action] at stem
  unfold C
  rw [action_scale, (factors t k).1, (factors t k).2, mul_assoc, spectrum, stem]
  ring

/-- Unshifted rank-one and rank-two coordinates. -/
def hval (t k a b : ℕ) := C t k 1 ![a] ![b]

def qval (t k a b u v : ℕ) := C t k 2 ![a,u] ![b,v]

theorem h_weight (a b : ℕ) : weight ![a] ![b] = a+b+1 := by simp [weight]

theorem q_weight (a b u v : ℕ) : weight ![a,u] ![b,v] = a+b+u+v+2 := by
  simp [weight, Fin.sum_univ_two]; omega

theorem h_act (f : Spectrum) (a b : ℕ) (p : 0 < a+b) :
    action 1 f ![a] ![b] = (if 0 < a then f 1 ![a-1] ![b] else 0) +
      (if 0 < b then f 1 ![a] ![b-1] else 0) := by
  have e (x : ℕ) : lower ![x] 0 1 = ![x-1] := by
    funext i; fin_cases i; simp [lower]
  rw [action]
  erw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  simp [e, show ¬(a = 0 ∧ b = 0) by omega]
  rfl

theorem h_step (t k a b : ℕ) (w : a+b+1 = t+1+(k+1)) :
    hval t (k+1) a b =
      D t (k+1) * (if b = 0 then (t:ℚ)+1 else if t ≤ a then (-1:ℚ)^b else 0) +
      ((if 0 < a then hval t k (a-1) b else 0) + (if 0 < b then hval t k a (b-1) else 0)) := by
  unfold hval
  rw [transfer, source₁ ((h_weight _ _).trans w) (by omega) (by omega), h_act _ a b (by omega)]
  simp

private theorem adjust₀ (a u : ℕ) : lower ![a,u] 0 1 = ![a-1,u] := by
  funext i; fin_cases i <;> simp [lower]

private theorem adjust₁ (a u : ℕ) : lower ![a,u] 1 1 = ![a,u-1] := by
  funext i; fin_cases i <;> simp [lower]

private theorem skip (a u : ℕ) : dropAt (d := 1) ![a,u] 1 = ![a] := by
  funext i; fin_cases i; rfl

/-- In rank two the last diagonal can be removed exactly at `u = v = 0`. -/
theorem q_act (f : Spectrum) (a b u v : ℕ) (ha : u < a) (hb : v < b) :
    action 1 f ![a,u] ![b,v] =
      f 2 ![a-1,u] ![b,v] + (if 0 < u then f 2 ![a,u-1] ![b,v] else 0) +
      (f 2 ![a,u] ![b-1,v] + if 0 < v then f 2 ![a,u] ![b,v-1] else 0) +
      if u = 0 ∧ v = 0 then f 1 ![a] ![b] else 0 := by
  rw [action]
  erw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, adjust₀, adjust₁, skip,
    show 1 ≤ a by omega, show 1 ≤ b by omega, show 1 ≠ a+b+1 by omega,
    show 1 ≠ u+b+1 by omega, show 1 ≠ a+v+1 by omega,
    ↓reduceIte, zero_add, Nat.sub_self, pow_zero, one_mul]
  by_cases h : u = 0 ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := h
    simp [sign]
  · simp [h]
    rfl

theorem q_step (t k a b u v : ℕ) (ha : u < a) (hb : v < b)
    (w : a+b+u+v+2 = t+1+(k+1)) :
    qval t (k+1) a b u v =
      D t (k+1) * (if v = 0 ∧ u < t ∧ t ≤ a then (-1:ℚ)^b else 0) +
      (qval t k (a-1) b u v + (if 0 < u then qval t k a b (u-1) v else 0) +
      (qval t k a (b-1) u v + if 0 < v then qval t k a b u (v-1) else 0) +
      if u = 0 ∧ v = 0 then hval t k a b else 0) := by
  unfold qval hval
  rw [transfer, source₂ ((q_weight _ _ _ _).trans w) (by omega), q_act _ a b u v ha hb]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show b ≠ 0 by omega, ↓reduceIte,
    Nat.add_lt_add_iff_right, add_zero]
  congr 2
  by_cases hv : v = 0 <;> by_cases hu : u < t <;> by_cases ht : t ≤ a <;>
    first | omega | simp [hv,hu,ht, show a < t ↔ ¬t ≤ a by omega]

theorem left_wall (t k u b v : ℕ) : qval t k u b u v = 0 := by
  rw [qval, C, repeat_left _ _ _ (i := 0) (j := 1) (by decide) rfl, mul_zero]

theorem right_wall (t k a u v : ℕ) : qval t k a v u v = 0 := by
  rw [qval, C, repeat_right _ _ _ (i := 0) (j := 1) (by decide) rfl, mul_zero]

end Bonsai.Brooms
