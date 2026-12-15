module

public import Record.Broom.Boundary

/-! Two explicit obstructions, and the exceptional second stem. -/

@[expose] public section
noncomputable section
namespace Bonsai.Brooms

@[simp] theorem sign_even (r : ℕ) : (-1:ℚ)^(2*r) = 1 := by rw [pow_mul]; norm_num
@[simp] theorem sign_odd (r : ℕ) : (-1:ℚ)^(2*r+1) = -1 := by rw [pow_succ, sign_even]; ring

theorem sign_lower (i : ℕ) : (-1:ℚ) ≤ (-1:ℚ)^i := by
  rcases Nat.even_or_odd i with e | e
  · rw [e.neg_pow, one_pow]; norm_num
  · rw [e.neg_pow, one_pow]

theorem split_two (n : ℕ) : ∃ r, n = 2*r ∨ n = 2*r+1 := ⟨n/2,by omega⟩

theorem H01 (t : ℕ) : H t 0 1 = 0 := by rw [H0 _ 0, H00]; simp

theorem Hodd (t r : ℕ) : H t 0 (2*r+1) = H t 0 (2*r) - D t (2*r+1) := by
  rw [H0, sign_odd]; ring

theorem Heven (t r : ℕ) : H t 0 (2*(r+1)) = H t 0 (2*r+1) + D t (2*r+2) := by
  rw [show 2*(r+1) = 2*r+1+1 by omega, H0, show 2*r+1+1 = 2*(r+1) by omega, sign_even,
    mul_one, show 2*(r+1) = 2*r+2 by omega]

theorem Jodd (t r : ℕ) (ht : 0 < t) :
    J t 0 (2*r+1) = J t 0 (2*r) + H t 0 (2*(r+1)) + D t (2*r+3) := by
  rw [Jstep _ _ _ ht]
  simp only [Nat.lt_irrefl, Nat.succ_pos, Nat.succ_sub_one, zero_add, ↓reduceIte,
    show 2*r+1+1 = 2*(r+1) by omega, sign_even, mul_one]

theorem Jeven (t r : ℕ) (ht : 0 < t) :
    J t 0 (2*(r+1)) = J t 0 (2*r+1) + H t 0 (2*(r+1)+1) - D t (2*r+4) := by
  rw [Jstep _ _ _ ht, sign_odd]
  simp only [Nat.lt_irrefl, show 0 < 2*(r+1) by omega, zero_add,
    show 2*(r+1)-1 = 2*r+1 by omega, show 2*(r+1)+2 = 2*r+4 by omega, ↓reduceIte]
  ring

/-- For every nontrivial stem, odd leaf counts beyond one give a negative hook. -/
theorem odd_bad (t r : ℕ) : H (t+1) 0 (2*(r+1)+1) < 0 := by
  have q (s : ℕ) : H (t+1) 0 (2*(s+1)+1) < H (t+1) 0 (2*s+1) := by
    rw [Hodd _ (s+1), Heven, show 2*(s+1)+1 = 2*s+2+1 by omega, pascal t (2*s+2)]
    linarith [D_pos t (2*s+2+1)]
  induction r with
  | zero => simpa only [mul_zero, zero_add, H01] using q 0
  | succ r ih => exact (q _).trans ih

/-- The adjacent pair cannot grow: Pascal increments are nondecreasing. -/
theorem pair_cap (t r : ℕ) : H (t+1) 0 (2*r) + H (t+1) 0 (2*r+1) ≤ (t:ℚ)+2 := by
  induction r with
  | zero => rw [mul_zero, H00, zero_add, H01]; push_cast; linarith
  | succ r ih =>
    rw [Hodd _ (r+1), Heven, show 2*(r+1)+1 = 2*r+2+1 by omega,
      pascal t (2*r+2), pascal t (2*r+1)]
    rw [Hodd] at ih ⊢
    linarith [mono t (2*r+2)]

/-- Longer stems fail for every even leaf count beyond zero. -/
theorem even_bad (t r : ℕ) : J (t+2) 0 (2*r) < 0 := by
  induction r with
  | zero => rw [mul_zero, J00 _ (by omega)]; exact neg_neg_of_pos (D_pos _ _)
  | succ r ih =>
    rw [Jeven _ _ (by omega), Jodd _ _ (by omega), pascal (t+1) (2*r+3)]
    have cap := pair_cap (t+1) (r+1)
    push_cast at cap
    linarith [large t (2*r+2)]

theorem H₂e (r : ℕ) : H 1 0 (2*r) = (r:ℚ)+2 := by
  induction r with
  | zero => norm_num [H00]
  | succ r ih => rw [Heven, Hodd, ih, linear, linear]; push_cast; ring

theorem H₂o (r : ℕ) : H 1 0 (2*r+1) = -(r:ℚ) := by
  rw [Hodd, H₂e, linear]; push_cast; ring

theorem J₂e (r : ℕ) : J 1 0 (2*r) = (r:ℚ)-3 := by
  induction r with
  | zero => rw [mul_zero, J00 _ (by decide), linear]; norm_num
  | succ r ih =>
    rw [Jeven _ _ (by decide), Jodd _ _ (by decide), ih, H₂e, H₂o, linear, linear]
    push_cast
    ring

theorem J₂o (r : ℕ) : J 1 0 (2*r+1) = 4*(r:ℚ)+4 := by
  rw [Jodd _ _ (by decide), J₂e, H₂e, linear]
  push_cast
  ring

end Bonsai.Brooms
