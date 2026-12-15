module

public import Record.Schur.Threshold
public import Record.Broom.Transfer
public import Record.Broom.Support

@[expose] public section

/-! From the actual Schur determinant and the cut law to structural signs.
`t` counts the unary vertices *above* the vertex where the forest splits.
Thus the stem of `plant (t+1) F` has length t+1. -/
noncomputable section
open Multiset
namespace Bonsai.Harmonic
open Moves Stem
variable {h : ℕ}

def lead (t : ℕ) (F : Forest h) :=
  (-1:ℚ)^(size F) * schur (plant (t+1) F) ((t+1) :: List.replicate (size F) 1)

theorem hook_partition (t k : ℕ) : PartitionOf (t+1+k) ((t+1) :: List.replicate k 1) := by
  simp [PartitionOf,List.pairwise_cons,List.sum_replicate]

theorem drop_sign (a b : ℕ) (p : 0 < a) : (-1:ℚ)^(a+b) * (-1)^(a-1) = -((-1)^b) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [Nat.succ_sub_one,pow_add,pow_succ]
  have e : (-1:ℚ)^a * (-1)^a = 1 := by rw [← mul_pow]; norm_num
  linear_combination -(-1:ℚ)^b * e

theorem cut_lead (t : ℕ) (F : Forest h) (q : ℕ × Forest h) (hq : q ∈ cuts F) :
    (-1:ℚ)^(size F) * action q.1 (spectrum (plant (t+1) q.2)) ![t] ![size F] = -lead t q.2 := by
  obtain ⟨hp,he⟩ := (cut_spec F).2 q hq
  have l : q.1 ≤ size F := by omega
  have lo : (if q.1 ≤ t then spectrum (plant (t+1) q.2) 1
      (lower ![t] 0 q.1) ![size F] else 0) = 0 := by
    split
    · apply support _ (by omega)
      intro i
      rw [Subsingleton.elim i 0]
      simp only [lower, Function.update_self,Matrix.cons_val_zero]; omega
    · rfl
  have d : lower ![size F] 0 q.1 = ![size q.2] := by
    funext i
    rw [Subsingleton.elim i 0]
    simp only [lower,Function.update_self,Matrix.cons_val_zero]; omega
  have ne : q.1 ≠ t + size F + 1 := by omega
  simp only [action,Nat.reduceAdd,Fin.sum_univ_one,lead,row_witness]
  erw [lo,ite_eq_left l,ite_eq_right ne,d,zero_add,add_zero,← mul_assoc,← he,drop_sign _ _ hp,neg_mul]

/-- The complete one-coordinate recurrence, including the empty forest. -/
theorem lead_step (t : ℕ) (F : Forest h) :
    (↑(t+1+size F) : ℚ)*lead t F =
      (if size F = 0 then ((t+1:ℕ):ℚ) else 1) - ((cuts F).map fun q => lead t q.2).sum := by
  have w : weight ![t] ![size F] = t+1+size F := by rw [Brooms.h_weight]; omega
  have sq : (-1:ℚ)^(size F) * (-1)^(size F) = 1 := by rw [← mul_pow]; norm_num
  have seed : (-1:ℚ)^(size F)*source (t+1+size F) (t+1) ![t] ![size F] =
      if size F = 0 then ((t+1:ℕ):ℚ) else 1 := by
    rw [source₁ w (by omega) (by omega)]
    by_cases z : size F = 0
    · simp [z]
    · simp only [Matrix.cons_val_zero,z,↓reduceIte,le_rfl,sq]
  rw [lead,row_witness,mul_left_comm,stem_rule F (by omega),mul_add,seed,
    ← Multiset.sum_map_mul_left,sub_eq_add_neg,← Multiset.sum_map_neg]
  congr 1
  apply congrArg Multiset.sum
  exact map_congr rfl (cut_lead t F)

theorem lead_zero (t : ℕ) : lead t (0 : Forest h) = 1 := by
  apply mul_left_cancel₀ (show ((t+1+size (0:Forest h):ℕ):ℚ) ≠ 0 by positivity)
  rw [lead_step]; simp

theorem lead_single (t : ℕ) (F : Forest h) : lead t (root F) = 0 := by
  induction F using WellFounded.induction (measure (size (h := h))).wf with
  | h F ih =>
    apply mul_left_cancel₀ (show ((t+1+size (root F):ℕ):ℚ) ≠ 0 by positivity)
    rw [lead_step,cuts_root,map_cons,sum_cons,lead_zero,map_map]
    have e : ((cuts F).map fun q => lead t (root q.2)).sum = 0 := by
      trans ((cuts F).map fun _ => (0:ℚ)).sum
      · apply congrArg Multiset.sum
        apply map_congr rfl
        intro q hq
        have sp := (cut_spec F).2 q hq
        exact ih q.2 (show size q.2 < size F by omega)
      · rw [map_const',sum_replicate,smul_zero]
    simp only [Function.comp_def,e,size_root,Nat.succ_ne_zero,↓reduceIte]; ring

theorem lead_root (F : Forest h) : lead 0 F = mean (W F) := by
  induction F using WellFounded.induction (measure (size (h := h))).wf with
  | h F ih =>
    apply mul_left_cancel₀ (show ((0+1+size F:ℕ):ℚ) ≠ 0 by positivity)
    rw [lead_step]
    have e := moment_eq 0 F
    simp only [moment,pow_zero,one_mul,Nat.cast_zero,add_zero] at e
    rw [show ((0+1+size F:ℕ):ℚ) = (size F:ℚ)+1 by push_cast; ring,e,zero_add,Nat.cast_one,ite_self]
    congr 1
    apply congrArg Multiset.sum
    apply map_congr rfl
    intro q hq
    have sp := (cut_spec F).2 q hq
    exact ih q.2 (show size q.2 < size F by omega)

/-- No positivity assumption on F or its components. -/
theorem root_identity (F : Forest h) :
    (-1:ℚ)^(size F) * schur (root F) (List.replicate (size (root F)) 1) = mean (W F) := by
  rw [size_root,List.replicate_succ]
  exact lead_root F

theorem root_test (F : Forest (h+1)) :
    (schur (root F) (List.replicate (size (root F)) 1) = 0 ↔
      F.card = 1 ∨ (Odd F.card ∧ F = F.card • leaf h)) ∧
    0 ≤ (-1:ℚ)^(size F) * schur (root F) (List.replicate (size (root F)) 1) := by
  rw [root_identity]
  refine ⟨?_,(W_pos F).nonneg⟩
  rw [← mean_criterion,← root_identity,mul_eq_zero]
  simp

theorem branch_star (F : Forest (h+1)) (ev : Even (size (root F))) (branch : 2 ≤ F.card)
    (ok : 0 ≤ schur (root F) (List.replicate (size (root F)) 1)) :
    F = F.card • leaf h := by
  have odd : Odd (size F) := by rwa [size_root,Nat.even_add_one,Nat.not_even_iff_odd] at ev
  obtain ⟨z,nn⟩ := root_test F
  rw [odd.neg_one_pow,neg_one_mul] at nn
  exact ((z.mp (le_antisymm (neg_nonneg.mp nn) ok)).resolve_left (by omega)).2

theorem even_rigidity (F : Forest (h+1)) (ev : Even (size (root F))) (branch : 2 ≤ F.card)
    (ok : SchurPositive (root F)) : F = F.card • leaf h := by
  apply branch_star F ev branch
  apply ok
  simp [PartitionOf,List.sum_replicate]

/-- Removing a whole arm contributes zero; all other cuts are exactly those of
A+B. No case analysis on grandchildren or height is needed. -/
theorem lead_pair (t : ℕ) (A B : Forest h) :
    lead t (root A + root B) = moment (t+2) (A+B) := by
  induction v : size A + size B using Nat.strong_induction_on generalizing A B with
  | ind n ih =>
    apply mul_left_cancel₀ (show ((t+1+size (root A+root B):ℕ):ℚ) ≠ 0 by positivity)
    rw [lead_step,show ((t+1+size (root A+root B):ℕ):ℚ) =
      (size (A+B):ℚ)+↑(t+2:ℕ)+1 by rw [size_add (root A),size_root,size_root,size_add]; push_cast; ring,
      moment_eq,ite_eq_right (by rw [size_add (root A),size_root]; omega),cuts_add,cuts_add]
    simp only [cuts_root,map_cons,map_map,Multiset.map_add,sum_cons,Multiset.sum_add,Function.comp_def,
      beside,zero_add,lead_single]
    congr 2
    · apply congrArg Multiset.sum
      apply map_congr rfl
      intro q hq
      have sp := (cut_spec A).2 q hq
      exact ih _ (show size q.2 + size B < n by omega) q.2 B rfl
    · apply congrArg Multiset.sum
      apply map_congr rfl
      intro q hq
      have sp := (cut_spec B).2 q hq
      exact ih _ (show size q.2 + size A < n by omega) q.2 A rfl

theorem initial_binary (t : ℕ) (A B : Forest h) :
    0 < (-1:ℚ)^(size (root A+root B)) * schur (plant (t+1) (root A+root B))
      ((t+1) :: List.replicate (size (root A+root B)) 1) := by
  change 0 < lead t (root A+root B)
  rw [lead_pair]
  exact moment_strict (t+1) _

theorem binary_obstruction (t : ℕ) (A B : Forest h) (odd : Odd (size (root A+root B))) :
    schur (plant (t+1) (root A+root B)) ((t+1) :: List.replicate (size (root A+root B)) 1) < 0 ∧
    ¬SchurPositive (plant (t+1) (root A+root B)) := by
  have g := initial_binary t A B
  rw [odd.neg_one_pow,neg_one_mul,neg_pos] at g
  exact ⟨g,fun ok => g.not_ge (ok _ (by rw [plant_size]; exact hook_partition t _))⟩
end Bonsai.Harmonic
