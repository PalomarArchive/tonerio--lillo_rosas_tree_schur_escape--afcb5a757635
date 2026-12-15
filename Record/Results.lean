module

public import Record.Shapes
public import Record.WidthThree
public import Record.Checks

/-! From unpacked determinants to rational Schur coefficients. -/

@[expose] public section
namespace Bonsai.Results
open Checks Scores Table Radix Minors

theorem order25 : size T25 = 25 := Family.size_branch 17 2 4 (by decide)

theorem order4 : size T4 = 4 := by simp [T4]

theorem top₁ : Encodes T25 W₁ (top M₁) := by
  rw [top_correct acts₁]
  exact pack_value point₁ _

theorem top₂ : Encodes T25 W₂ (top M₂) := by
  rw [top_correct acts₂]
  exact pack_value point₂ _

theorem top₃ : Encodes T25 W₃ (top M₃) := by
  rw [top_correct acts₃]
  exact pack_value point₃ _

theorem little₁ : Encodes T4 W₁ (small M₁) := by
  rw [small_correct acts₁]
  exact pack_value point₁ _

theorem little₂ : Encodes T4 W₂ (small M₂) := by
  rw [small_correct acts₂]
  exact pack_value point₂ _

variable {h : ℕ} {F : Forest h} {N n : ℕ} {l : List ℕ}

theorem hook_unit (e : size F = n) (n₀ : 0 < n) (bd : n ≤ 25)
    (w : Encodes F W₁ N) (p : PartitionOf n l) (r : row l 1 ≤ 1) :
    (n.factorial : ℚ) * schur F l = net (score₁ N (arms 1 l 0)) := by
  obtain ⟨rk,t⟩ := Shapes.hook p n₀ r
  have eq := identify F l (arms 1 l) (legs 1 l) rk (fun _ => rfl) (fun _ => rfl)
  rw [e] at eq
  exact eq.trans (coeff₁ w (e.trans_le bd) _ _ _ _ rfl rfl (t.trans e.symm))

theorem min_scaled (p : PartitionOf 25 l) (r : row l 2 ≤ 2) :
    (gap : ℚ) ≤ (Nat.factorial 25 : ℚ) * schur T25 l := by
  by_cases h : row l 1 ≤ 1
  · rw [hook_unit order25 (by decide) le_rfl top₁ p h]
    have t := (Shapes.hook p (by decide) h).2
    exact above_spec (check_spec one (i := arms 1 l 0) (by omega))
  · obtain ⟨rk,ac,bd,t⟩ := Shapes.square p (by omega) r
    have eq := identify T25 l (arms 2 l) (legs 2 l) rk (fun _ => rfl) (fun _ => rfl)
    rw [order25] at eq
    rw [eq, coeff₂ top₂ order25.le _ _ _ _ _ _ rfl rfl rfl rfl (t.trans order25.symm)]
    exact square_bound ac bd (by omega)

theorem gap_value : (gap : ℚ) = (Nat.factorial 25 : ℚ) * (12517/10094700) := by
  rw [show Nat.factorial 25 = 15511210043330985984000000 by rfl]
  norm_num [gap]

theorem lower (p : PartitionOf 25 l) (r : row l 2 ≤ 2) : 12517/10094700 ≤ schur T25 l := by
  have e := min_scaled p r
  rw [gap_value] at e
  exact le_of_mul_le_mul_left e (by positivity)

theorem positive (p : PartitionOf 25 l) (r : row l 2 ≤ 2) : 0 < schur T25 l :=
  lt_of_lt_of_le (by norm_num) (lower p r)

theorem minimum : schur T25 (2 :: List.replicate 23 1) = 12517/10094700 := by
  have p : PartitionOf 25 (2 :: List.replicate 23 1) := by
    simp [PartitionOf, List.pairwise_cons]
  apply mul_left_cancel₀ (show (Nat.factorial 25 : ℚ) ≠ 0 by positivity)
  rw [hook_unit order25 (by decide) le_rfl top₁ p (by decide), ← gap_value]
  exact gain_spec sharp

theorem loss : schur T25 outside = -35680876673/181704600 := by
  have eq := identify T25 outside ![2,1,0] ![13,5,1] (by rfl)
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  rw [order25] at eq
  apply mul_left_cancel₀ (show (Nat.factorial 25 : ℚ) ≠ 0 by positivity)
  rw [eq, coeff₃ top₃ order25, loss_spec three,
    show Nat.factorial 25 = 15511210043330985984000000 by rfl]
  norm_num [debt]

theorem bad : PartitionOf 25 outside ∧ row outside 2 = 3 ∧ schur T25 outside < 0 := by
  refine ⟨?_, rfl, by rw [loss]; norm_num⟩
  unfold outside
  rw [show List.replicate 4 3 ++ List.replicate 3 2 ++ List.replicate 7 1 =
    [3,3,3,3,2,2,2,1,1,1,1,1,1,1] by rfl]
  simp [PartitionOf, List.pairwise_cons]

theorem fails : ¬ SchurPositive T25 := by
  intro ok
  have pos := ok outside (by rw [order25]; exact bad.1)
  exact not_lt_of_ge pos bad.2.2

theorem small_hooks (p : PartitionOf 4 l) (r : row l 1 ≤ 1) : 0 ≤ schur T4 l := by
  have e := hook_unit order4 (by decide) (by decide) little₁ p r
  have t := (Shapes.hook p (by decide) r).2
  have lo := above_spec (check_spec hooks (i := arms 1 l 0) (by omega))
  rw [← e, Nat.cast_zero] at lo
  exact nonneg_of_mul_nonneg_right lo (by positivity)

theorem small_loss : schur T4 [2,2] = -1/4 := by
  have eq := identify T4 [2,2] ![1,0] ![1,0] (by rfl)
    (by intro i; fin_cases i <;> rfl) (by intro i; fin_cases i <;> rfl)
  rw [order4] at eq
  apply mul_left_cancel₀ (show (Nat.factorial 4 : ℚ) ≠ 0 by positivity)
  rw [eq, coeff₂ little₂ (by rw [order4]; decide) _ _ 1 1 0 0 rfl rfl rfl rfl order4.symm,
    loss_spec elbow, show Nat.factorial 4 = 24 by rfl]
  norm_num

end Bonsai.Results
