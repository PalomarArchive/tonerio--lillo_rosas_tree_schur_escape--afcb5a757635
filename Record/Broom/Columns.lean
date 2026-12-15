module

public import Record.Broom.Edges

/-! The positive boundary for stars and for the exceptional second stem. -/

@[expose] public section
noncomputable section
namespace Bonsai.Brooms

theorem star_pair (a r : ℕ) : 1 ≤ H 0 a (2*r) ∧ 0 ≤ H 0 a (2*r+1) := by
  induction a generalizing r with
  | zero =>
    induction r with
    | zero => norm_num [H00, H01]
    | succ r ih => rw [Hodd _ (r+1), Heven, constant, constant]; constructor <;> linarith [ih.2]
  | succ a left =>
    have pay (s : ℕ) (h : 1 ≤ H 0 (a+1) (2*s)) : 0 ≤ H 0 (a+1) (2*s+1) := by
      rw [Hstep, constant, sign_odd]
      linarith [(left s).2]
    suffices 1 ≤ H 0 (a+1) (2*r) from ⟨this, pay _ this⟩
    induction r with
    | zero =>
      have q := (left 0).1
      rw [mul_zero] at q ⊢
      rw [Hrow, constant]
      norm_num
      linarith
    | succ r ih =>
      rw [show 2*(r+1) = 2*r+1+1 by omega, Hstep, constant,
        show 2*r+1+1 = 2*(r+1) by omega, sign_even]
      linarith [(left (r+1)).1,pay _ ih]

theorem star_nonneg (a b : ℕ) : 0 ≤ H 0 a b := by
  obtain ⟨r,rfl|rfl⟩ := split_two b
  · exact zero_le_one.trans (star_pair a r).1
  · exact (star_pair a r).2

theorem H₃ (r : ℕ) :
    H 1 1 (2*r) = 4*(r:ℚ)+6 ∧ H 1 1 (2*r+1) = (r:ℚ)+3 := by
  suffices h : H 1 1 (2*r) = 4*(r:ℚ)+6 by
    refine ⟨h,?_⟩
    rw [Hstep 1 0, h, H₂o, linear, sign_odd]
    push_cast; ring
  induction r with
  | zero => rw [mul_zero, Hrow 1 0, H00, linear]; norm_num
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, Hstep 1 0, Hstep 1 0, ih,
      show 2*r+1+1 = 2*(r+1) by omega, H₂o, H₂e, linear, linear, sign_odd, sign_even]
    push_cast; ring

theorem H₄row : H 1 2 0 = 12 := by
  rw [Hrow 1 1, Hrow 1 0, H00, linear, linear]; norm_num

theorem H₄ (r : ℕ) : 4*(r:ℚ)+8 ≤ H 1 2 (2*r) ∧ 2*(r:ℚ)+6 ≤ H 1 2 (2*r+1) := by
  have pay (s : ℕ) (h : 4*(s:ℚ)+8 ≤ H 1 2 (2*s)) : 2*(s:ℚ)+6 ≤ H 1 2 (2*s+1) := by
    rw [Hstep 1 1, (H₃ s).2, sign_odd, linear]
    push_cast
    linarith [show 0 ≤ (s:ℚ) by positivity]
  suffices h : 4*(r:ℚ)+8 ≤ H 1 2 (2*r) from ⟨h,pay _ h⟩
  induction r with
  | zero => norm_num [H₄row]
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, Hstep 1 1,
      show 2*r+1+1 = 2*(r+1) by omega, sign_even, linear, (H₃ _).1]
    push_cast
    linarith [pay r ih, show 0 ≤ (r:ℚ) by positivity]

theorem long_H (a b : ℕ) : (a:ℚ)+b+5 ≤ H 1 (a+2) b := by
  induction a generalizing b with
  | zero =>
    obtain ⟨r,rfl|rfl⟩ := split_two b <;> push_cast <;>
      linarith [(H₄ r).1,(H₄ r).2,show 0 ≤ (r:ℚ) by positivity]
  | succ a left =>
    induction b with
    | zero =>
      rw [Hrow 1 (a+2), linear]
      push_cast
      linarith [left 0,show 0 ≤ (a:ℚ) by positivity]
    | succ b ih =>
      rw [Hstep 1 (a+2), linear]
      have e := left (b+1)
      push_cast at e ih ⊢
      have v := mul_le_mul_of_nonneg_left (sign_lower (b+1))
        (by positivity : 0 ≤ (a:ℚ)+2+1+(b+1)+1)
      linarith

theorem side_H (a b : ℕ) : 0 ≤ H 1 (a+1) b := by
  cases a with
  | zero =>
    obtain ⟨r,rfl|rfl⟩ := split_two b
    · rw [(H₃ _).1]; positivity
    · rw [(H₃ _).2]; positivity
  | succ a => exact le_trans (by positivity) (long_H a b)

theorem Jbase (a : ℕ) : J 1 (a+1) 0 = J 1 a 0 + H 1 (a+1) 1 - ((a:ℚ)+4) := by
  rw [Jstep _ _ _ (by decide)]
  simp; ring

theorem Jmore (a b : ℕ) : J 1 (a+1) (b+1) =
    J 1 a (b+1) + J 1 (a+1) b + H 1 (a+1) (b+2) + ((a:ℚ)+b+5) * (-1:ℚ)^(b+2) := by
  rw [Jstep _ _ _ (by decide)]
  simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_one, linear]
  push_cast; ring

theorem J₃base : J 1 1 0 = -4 := by
  rw [Jbase 0, J00 _ (by decide), linear, (H₃ 0).2]; norm_num

theorem J₃ (r : ℕ) : 4 ≤ J 1 1 (2*r+1) ∧ 0 ≤ J 1 1 (2*r+2) := by
  have pay (s : ℕ) (h : 4 ≤ J 1 1 (2*s+1)) : 0 ≤ J 1 1 (2*s+2) := by
    rw [Jmore 0 (2*s+1), show 2*s+1+1 = 2*(s+1) by omega, J₂e,
      show 2*s+1+2 = 2*(s+1)+1 by omega, (H₃ _).2, sign_odd]
    push_cast; linarith
  suffices h : 4 ≤ J 1 1 (2*r+1) from ⟨h,pay r h⟩
  induction r with
  | zero =>
    rw [Jmore 0 _, J₂o, J₃base, show 2*0+2 = 2*1 by rfl, (H₃ 1).1, sign_even]
    norm_num
  | succ r ih =>
    rw [Jmore 0 _, J₂o, show 2*(r+1)+2 = 2*(r+2) by omega, (H₃ _).1,
      sign_even, show 2*(r+1) = 2*r+2 by omega]
    push_cast
    linarith [pay _ ih, show 0 ≤ (r:ℚ) by positivity]

theorem J₃side (b : ℕ) : 0 ≤ J 1 1 (b+1) := by
  obtain ⟨r,rfl|rfl⟩ := split_two b
  · exact le_trans (by norm_num) (J₃ r).1
  · exact (J₃ r).2

theorem long_J (a b : ℕ) : 0 ≤ J 1 (a+2) b := by
  induction b generalizing a with
  | zero =>
    induction a with
    | zero =>
      rw [Jbase 1, J₃base, Hstep 1 1 0, H₄row, (H₃ 0).2, linear]
      norm_num
    | succ a ih =>
      rw [Jbase (a+2)]
      have h := long_H (a+1) 1
      push_cast at h ⊢
      linarith
  | succ b prev =>
    induction a with
    | zero =>
      rw [Jmore 1 b]
      have h := long_H 0 (b+2)
      push_cast at h ⊢
      linarith [J₃side b,prev 0, mul_le_mul_of_nonneg_left (sign_lower (b+2))
        (by positivity : 0 ≤ (1:ℚ)+b+5)]
    | succ a left =>
      rw [Jmore (a+2) b]
      have h := long_H (a+1) (b+2)
      push_cast at h ⊢
      linarith [prev (a+1), mul_le_mul_of_nonneg_left (sign_lower (b+2))
        (by positivity : 0 ≤ (a:ℚ)+2+b+5)]

theorem elbow_high (a b : ℕ) (hi : 8 ≤ a+b+2) : 0 ≤ J 1 a b := by
  match a with
  | 0 =>
    obtain ⟨r,rfl|rfl⟩ := split_two b
    · rw [J₂e]
      exact sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ r by omega))
    · rw [J₂o]; positivity
  | 1 => cases b with
    | zero => omega
    | succ b => exact J₃side _
  | a+2 => exact long_J _ _

end Bonsai.Brooms
