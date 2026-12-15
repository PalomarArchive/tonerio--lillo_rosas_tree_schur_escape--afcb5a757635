module

public import Record.Broom.Classification

/-! Padding by isolated components. The normalization of the unpadded broom
is kept fixed; adding a leaf has no charge term. -/

@[expose] public section
noncomputable section
namespace Bonsai.Brooms
open Moves Stem
variable {d h t k r : ℕ}

@[simp] theorem pad_zero (F : Forest (h+1)) : pad F 0 = F := by simp [pad]

theorem pad_succ (F : Forest (h+1)) (r : ℕ) : pad F (r+1) = pad F r + leaf h := by
  rw [pad, succ_nsmul, ← add_assoc, pad]

theorem pad_mono (F : Forest (h+1)) {u v : ℕ} (uv : u ≤ v) (p : SchurPositive (pad F u)) :
    SchurPositive (pad F v) := by
  induction v, uv using Nat.le_induction with
  | base => exact p
  | succ v _ ih => rw [pad_succ]; exact leaf_positive ih

theorem pad_pos (F : Forest (h+1)) (r : ℕ) (p : SchurPositive F) : SchurPositive (pad F r) :=
  pad_mono F (Nat.zero_le _) (by rwa [pad_zero])

def P (t k r : ℕ) := scaled (pad (broom (t+1) k) r) (scale t k)

@[simp] theorem P_zero (t k : ℕ) : P t k 0 = C t k := by rw [P, pad_zero]; rfl

theorem P_succ (t k r : ℕ) (a b : Vec (d+1)) :
    P t k (r+1) _ a b = action 1 (P t k r) a b := by
  unfold P scaled
  rw [action_scale, pad_succ, pieri]

theorem P_wrong (t k r : ℕ) (a b : Vec d) (w : weight a b ≠ t+1+k+r) :
    P t k r _ a b = 0 := by
  rw [P, scaled, wrong_size, mul_zero]
  rw [pad, size_add, broom_size, size_smul, size_leaf, mul_one]
  exact w

theorem P_safe : SchurPositive (pad (broom (t+1) k) r) ↔ ∀ d, Good (P t k r) d := by
  rw [characterization]
  constructor
  · exact fun v d a b ha hb => mul_nonneg (scale_pos _ _).le (v d _ _ ha hb)
  · exact fun v d a b ha hb => nonneg_of_mul_nonneg_right (v d _ _ ha hb) (scale_pos _ _)

theorem P_empty (t k r : ℕ) : Good (P t k r) 0 := by
  intro a b _ _
  rw [P_wrong _ _ _ _ _ (by simp [weight]; omega)]

theorem P_left (t k r u b v : ℕ) : P t k r 2 ![u,u] ![b,v] = 0 := by
  rw [P, scaled, repeat_left _ _ _ (i := 0) (j := 1) (by decide) rfl, mul_zero]

theorem P_right (t k r a u v : ℕ) : P t k r 2 ![a,u] ![v,v] = 0 := by
  rw [P, scaled, repeat_right _ _ _ (i := 0) (j := 1) (by decide) rfl, mul_zero]

private theorem P_below (t k r a b : ℕ) (h : a < t) : P t k r 1 ![a] ![b] = 0 := by
  induction r generalizing a b with
  | zero => rw [P_zero]; exact h_below t k a b h
  | succ r ih =>
    by_cases p : 0 < a+b
    · rw [P_succ, h_act _ _ _ p, ih (a-1) b (by omega), ih a (b-1) h]
      simp
    · exact P_wrong _ _ _ _ _ (by rw [h_weight]; omega)

theorem P_boundary (t k r : ℕ) : P t k r 1 ![t] ![k+r] = H t 0 k := by
  induction r with
  | zero => rw [P_zero,H,hval,zero_add]; rfl
  | succ r ih =>
    have hx : (if 0 < t then P t k r 1 ![t-1] ![k+(r+1)] else 0) = 0 := by
      split
      · exact P_below _ _ _ _ _ (by omega)
      · rfl
    rw [P_succ, h_act _ _ _ (by omega), hx, zero_add, ite_eq_left (by omega),
      show k+(r+1)-1 = k+r by omega, ih]

theorem permanent (t k r : ℕ) (odd : Odd k) (hk : 3 ≤ k) :
    schur (pad (broom (t+2) k) r) ((t+2) :: List.replicate (k+r) 1) < 0 := by
  obtain ⟨b,rfl⟩ := odd
  obtain ⟨j,rfl⟩ : ∃ j, b = j+1 := ⟨b-1,by omega⟩
  have x := P_boundary (t+1) (2*(j+1)+1) r
  have z := x.trans_lt (odd_bad t j)
  rw [row_witness (t+1)]
  exact neg_of_mul_neg_right z (scale_pos _ _).le

theorem permanent_bad (t k r : ℕ) (odd : Odd k) (hk : 3 ≤ k) :
    ¬ SchurPositive (pad (broom (t+2) k) r) := by
  intro ok
  apply not_lt_of_ge (ok ((t+2) :: List.replicate (k+r) 1) ?_) (permanent t k r odd hk)
  rw [pad, size_add, broom_size, size_smul, size_leaf]
  simp [PartitionOf,List.pairwise_cons,List.sum_replicate,add_assoc]

theorem P_hooks (k r : ℕ) (even : Even k) : Good (P 1 k r) 1 := by
  induction r with
  | zero => rw [P_zero]; exact planted_rim k even
  | succ r ih =>
    intro a b ha hb
    rw [P_succ]
    exact promote ih (fun _ _ p q _ _ => P_empty 1 k r _ _ p q) a b ha hb

/-- A corner hook contributes at least three units on an even layer. -/
theorem reserve (k a b : ℕ) (even : Even k) (ha : 0 < a) (hb : 0 < b)
    (w : a+b = k+1) : 3 ≤ hval 1 k a b := by
  obtain ⟨x,rfl⟩ : ∃ x, a = 1+x := ⟨a-1,by omega⟩
  rw [show k = x+b by omega]
  change 3 ≤ H 1 x b
  match x with
  | 0 =>
    obtain ⟨s,eq⟩ := even
    rw [show b = 2*s by omega, H₂e]
    have : 1 ≤ (s:ℚ) := by exact_mod_cast (show 1 ≤ s by omega)
    linarith
  | 1 =>
    obtain ⟨s,rfl|rfl⟩ := split_two b
    · rw [(H₃ s).1]; linarith [show 0 ≤ (s:ℚ) by positivity]
    · rw [(H₃ s).2]; linarith [show 0 ≤ (s:ℚ) by positivity]
  | x+2 =>
    exact le_trans (by linarith [show 0 ≤ (x:ℚ) by positivity, show 0 ≤ (b:ℚ) by positivity])
      (long_H x b)

end Bonsai.Brooms
