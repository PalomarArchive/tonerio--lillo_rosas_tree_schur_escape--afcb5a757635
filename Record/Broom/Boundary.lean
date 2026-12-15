module

public import Record.Broom.Transfer

/-! The first-row boundary. `H t a b` is the hook `(t+1+a,1^b)`,
`J t a b` the elbow `(t+1+a,2,1^b)`. Both are actual scaled coefficients. -/

@[expose] public section
noncomputable section
namespace Bonsai.Brooms
open Moves Stem

theorem h_below (t k a b : ℕ) (ht : a < t) : hval t k a b = 0 := by
  induction k generalizing a b with
  | zero =>
    rw [hval, C_base, line]
    simp [show a ≠ t by omega]
  | succ k ih =>
    by_cases e : a+b+1 = t+1+(k+1)
    · rw [h_step _ _ _ _ e, ih (a-1) b (by omega), ih a (b-1) ht]
      simp [show b ≠ 0 by omega, show ¬t ≤ a by omega]
    · exact C_wrong _ _ _ _ (by rwa [h_weight])

theorem j_below (t k a b : ℕ) (ht : a < t) : qval t k a b 0 0 = 0 := by
  induction k generalizing a b with
  | zero => rw [qval, C_base, line, mul_zero]
  | succ k ih =>
    by_cases ha : a = 0
    · subst a; exact left_wall _ _ _ _ _
    by_cases hb : b = 0
    · subst b; exact right_wall _ _ _ _ _
    by_cases e : a+b+0+0+2 = t+1+(k+1)
    · rw [q_step _ _ _ _ _ _ (by omega) (by omega) e,
        ih (a-1) b (by omega), ih a (b-1) ht, h_below _ _ _ _ ht]
      simp [show ¬t ≤ a by omega]
    · exact C_wrong _ _ _ _ (by rwa [q_weight])

def H (t a b : ℕ) := hval t (a+b) (t+a) b

def J (t a b : ℕ) := qval t (a+b+2) (t+a) (b+1) 0 0

@[simp] theorem D_zero (t : ℕ) : D t 0 = 1 := by simp [D]
@[simp] theorem D_one (t : ℕ) : D t 1 = (t:ℚ)+1 := by simp [D]
@[simp] theorem constant (k : ℕ) : D 0 k = 1 := by simp [D]
@[simp] theorem linear (k : ℕ) : D 1 k = (k:ℚ)+1 := by
  rw [D, Nat.add_comm, ← Nat.choose_symm (Nat.le_succ k)]
  simp

theorem pascal (t k : ℕ) : D (t+1) (k+1) = D (t+1) k + D t (k+1) := by
  unfold D
  rw [show t+(k+1) = t+1+k by omega]
  exact_mod_cast (Nat.choose_succ_succ (t+1+k) k)

theorem D_pos (t k : ℕ) : 0 < D t k := by
  unfold D
  exact_mod_cast (Nat.choose_pos (show k ≤ t+k by omega))

theorem mono (t k : ℕ) : D t k ≤ D t (k+1) := by
  cases t with
  | zero => simp
  | succ t => rw [pascal]; exact le_add_of_nonneg_right (D_pos _ _).le

theorem large (t k : ℕ) : (t:ℚ)+3 ≤ D (t+1) (k+2) := by
  have low : 1 ≤ D t 2 := by
    have := mono t 0
    rw [D_zero] at this
    exact this.trans (mono t 1)
  induction k with
  | zero => rw [pascal _ 1, D_one]; push_cast; linarith
  | succ k ih => exact ih.trans (mono _ _)

theorem H00 (t : ℕ) : H t 0 0 = (t:ℚ)+1 := by
  rw [H, hval, C_base, line]; simp

theorem Hrow (t a : ℕ) : H t (a+1) 0 = H t a 0 + D t (a+1) * ((t:ℚ)+1) := by
  unfold H
  rw [h_step _ _ _ _ (by omega)]
  simp [add_comm]

theorem H0 (t b : ℕ) : H t 0 (b+1) = H t 0 b + D t (b+1) * (-1)^(b+1) := by
  unfold H
  rw [zero_add, zero_add, h_step _ _ _ _ (by omega)]
  have v : (if 0 < t then hval t b (t-1) (b+1) else 0) = 0 := by
    split
    · exact h_below _ _ _ _ (by omega)
    · rfl
  simp only [add_zero, v, zero_add, Nat.succ_ne_zero, le_refl, Nat.succ_pos,
    Nat.succ_sub_one, ↓reduceIte]
  rw [add_comm]

theorem Hstep (t a b : ℕ) : H t (a+1) (b+1) =
    H t (a+1) b + H t a (b+1) + D t (a+1+(b+1)) * (-1)^(b+1) := by
  unfold H
  rw [show a+1+(b+1) = a+1+b+1 by omega, h_step _ _ _ _ (by omega)]
  simp only [Nat.succ_ne_zero, show t ≤ t+(a+1) by omega, Nat.succ_pos,
    show 0 < t+(a+1) by omega, Nat.succ_sub_one, ↓reduceIte,
    show t+(a+1)-1 = t+a by omega, show a+(b+1) = a+1+b by omega]
  ring

theorem Jstep (t a b : ℕ) (ht : 0 < t) :
    J t a b = (if 0 < a then J t (a-1) b else 0) + (if 0 < b then J t a (b-1) else 0) +
      H t a (b+1) + D t (a+b+2) * (-1)^(b+1) := by
  have x : qval t (a+b+1) (t+a-1) (b+1) 0 0 = if 0 < a then J t (a-1) b else 0 := by
    split
    · unfold J
      rw [show a-1+b+2 = a+b+1 by omega, show t+(a-1) = t+a-1 by omega]
    · exact j_below _ _ _ _ (by omega)
  have y : qval t (a+b+1) (t+a) b 0 0 = if 0 < b then J t a (b-1) else 0 := by
    split
    · unfold J
      rw [show a+(b-1)+2 = a+b+1 by omega, show b-1+1 = b by omega]
    · rw [show b = 0 by omega, right_wall]
  rw [J, q_step _ _ _ _ _ _ (by omega) (by omega) (by omega), Nat.succ_sub_one, x, y, H]
  simp only [ht, Nat.le_add_right, and_self, lt_self_iff_false, ↓reduceIte, add_zero]
  ring_nf

@[simp] theorem J00 (t : ℕ) (ht : 0 < t) : J t 0 0 = -D t 2 := by
  rw [Jstep t 0 0 ht, H0, H00]
  simp

end Bonsai.Brooms
