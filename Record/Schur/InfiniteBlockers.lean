module

public import Record.Schur.EscapeSeries

@[expose] public section

/-! All leaf counts L≥1 with the original escape core are permanent
obstructions, not just L=17 or L=19. The proof is independent of the
finite interpolation certificates for those two individual trees. -/
noncomputable section
namespace Bonsai.Four
open Alphabet Harmonic Polynomial Family JT

def leftEnd (t : ℚ) := 70868160+149618160*t+121613980*t^2+50666000*t^3+
    11843125*t^4+1566875*t^5+109375*t^6+3125*t^7

def rightEnd (t : ℚ) := 74741760+188962560*t+182670080*t^2+90350400*t^3+
    24536000*t^4+3480000*t^5+200000*t^6

def denominator (t : ℚ) := (t+2)*(t+3)*(t+4)*(t+5)*(t+6)*(t+7)*(t+8)*(t+9)

def term (t a : ℚ) (j : ℕ) : ℚ := (1-a*(-4)^j)/(5*(t+(j:ℚ)+2))

theorem term_eq (k j : ℕ) : fraction (k+1+j) = term k ((-4:ℚ)^(k+2)) j := by
  unfold fraction term
  rw [show k+1+j+1=k+2+j by omega,pow_add (-4:ℚ) (k+2)]
  push_cast;ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem clear_series (t a : ℚ) (ht : 0 ≤ t) :
    5*denominator t*(-256*term t a 0 -1020*term t a 2 -1315*term t a 3 +1920*term t a 4 +
      2706*term t a 5 +980*term t a 6 +110*term t a 7) = leftEnd t - a*rightEnd t := by
  unfold term denominator
  push_cast
  simp only [add_zero,add_assoc]
  norm_num
  field_simp
  unfold leftEnd rightEnd
  ring

theorem series_closed (k : ℕ) :
    5*denominator k*(3125 * mean (Y4^(k+1)*V core)) =
      leftEnd k - (-4:ℚ)^(k+2)*rightEnd k := by
  rw [series,show fraction (k+1) = term k ((-4:ℚ)^(k+2)) 0 from term_eq k 0,
    term_eq,term_eq,term_eq,term_eq,term_eq,term_eq]
  exact clear_series _ _ (by positivity)

theorem degree_gain (k : ℕ) : (k:ℚ)+2 ≤ 4^(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [show k+1+2=k+2+1 by omega,pow_succ,Nat.cast_succ];linarith

theorem end_gap (k : ℕ) : (-1:ℚ)^(k+2)*leftEnd k < 4^(k+2)*rightEnd k := by
  have x : 0 < leftEnd k := by unfold leftEnd;positivity
  have y : 0 < rightEnd k := by unfold rightEnd;positivity
  have a : (-1:ℚ)^(k+2) ≤ 1 := by
    rcases Nat.even_or_odd (k+2) with h|h
    · rw [h.neg_one_pow]
    · rw [h.neg_one_pow];norm_num
  have gap (t : ℚ) : (t+2)*rightEnd t - leftEnd t =
      78615360+303048720*t+432688740*t^2+312704880*t^3+127579275*t^4+
      29929125*t^5+3770625*t^6+196875*t^7 := by unfold rightEnd leftEnd;ring
  have mid : leftEnd k < ((k:ℚ)+2)*rightEnd k := by
    rw [← sub_pos,gap];positivity
  exact lt_of_le_of_lt (mul_le_of_le_one_left x.le a)
    (lt_of_lt_of_le mid (mul_le_mul_of_nonneg_right (degree_gain k) y.le))

theorem branch_closed (k : ℕ) :
    (15625 * denominator k)*eval 0 (spec 4 (record (branch (k+1) 2 4))) =
      4*((-1:ℚ)^(k+2)*leftEnd k - 4^(k+2)*rightEnd k) := by
  rw [branch_value]
  have e := series_closed k
  have s : (-1:ℚ)^(k+2)*(-4)^(k+2)=4^(k+2) := by rw [← mul_pow];norm_num
  linear_combination 4*(-1:ℚ)^(k+2)*e - 4*rightEnd k*s

/-- Negative specialization at four equally weighted odd variables. -/
theorem permanent_negative (l : ℕ) (hl : 0 < l) :
    eval 0 (spec 4 (record (branch l 2 4))) < 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have h := (branch_closed k).trans_lt (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (end_gap k)))
  exact neg_of_mul_neg_right h (by unfold denominator;positivity)

/-- Infinite all-partners obstruction, with arbitrary heights and no
positivity assumption on the partner. -/
theorem infinite_blockers (l k : ℕ) (hl : 0 < l) (G : Forest (6+k)) :
    ¬ SchurPositive (widen (branch l 2 4) k + G) := by
  apply negative_blocker _ G
  clear G
  have sz : size (widen (branch l 2 4) k) = size (branch l 2 4) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [widen,lift_size,ih]
  rw [spec_record,sz,raw_widen,← spec_record]
  exact permanent_negative _ hl
end Bonsai.Four
