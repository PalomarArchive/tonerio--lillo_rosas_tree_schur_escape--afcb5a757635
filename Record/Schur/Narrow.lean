module

public import Record.Schur.LargePadding

@[expose] public section

/-! A negative equal-odd-alphabet evaluation forces a genuine negative shape
of bounded *first row*. This bound persists through every isolated padding. -/
noncomputable section
namespace Bonsai.Face
open JT Alphabet Harmonic Polynomial
variable {h d : ℕ}

theorem narrow_negative {F : Forest h} (neg : point d (record F) < 0) :
    ∃ l, PartitionOf (size F) l ∧ row l 0 ≤ d ∧ schur F l < 0 := by
  by_contra! no
  rw [record_expansion,map_sum] at neg
  apply neg.not_ge
  apply Finset.sum_nonneg
  intro l hl
  have p := mem_diagrams.mp hl
  rw [map_mul,point_C]
  by_cases b : row l 0 ≤ d
  · exact mul_nonneg (no l p b) (schur_positive d p).ev
  · rw [← point_cut d,width_zero (not_le.mp b),map_zero,mul_zero]

theorem point_leaf (d h : ℕ) : point d (record (leaf h)) = d := by
  change eval 0 (spec d (record (leaf h))) = d
  rw [Twig.odd_eval,size_leaf,leaf,Twig.graft,Twig.empty,Twig.L,J_one]
  simp

theorem point_padding (d : ℕ) (F : Forest (h+1)) (r : ℕ) :
    point d (record (pad F r)) = point d (record F) * (d:ℚ)^r := by
  induction r with
  | zero => simp [pad]
  | succ r ih =>
    rw [show pad F (r+1) = pad F r + leaf h by rw [pad,pad,succ_nsmul,add_assoc],
      record_mul,map_mul,point_leaf,ih,pow_succ,mul_assoc]

/-- For each number of additional leaves there is a negative shape of width
at most four; neither which shape nor its rank needs to persist. -/
theorem negative_four (l : ℕ) (hl : 0 < l) (r : ℕ) :
    ∃ u, PartitionOf (l+8+r) u ∧ row u 0 ≤ 4 ∧ schur (pad (Family.branch l 2 4) r) u < 0 := by
  have e : size (pad (Family.branch l 2 4) r) = l+8+r := by
    rw [pad,size_add,Family.size_branch _ _ _ (by omega),size_smul,size_leaf];omega
  rw [← e]
  apply narrow_negative
  rw [point_padding]
  exact mul_neg_of_neg_of_pos (Four.permanent_negative l hl) (by positivity)

theorem gap_narrow (r : ℕ) :
    (∀ l, PartitionOf (25+r) l → row l 2 ≤ 2 → 12517/10094700 ≤ schur (pad T25 r) l) ∧
    ∃ l, PartitionOf (25+r) l ∧ 3 ≤ row l 2 ∧ row l 0 ≤ 4 ∧ schur (pad T25 r) l < 0 := by
  have h := (permanent_escape r).1
  unfold Window at h
  rw [show size (pad T25 r) = 25+r by rw [pad,size_add,Results.order25,size_smul,size_leaf,mul_one]] at h
  refine ⟨h,?_⟩
  obtain ⟨l,p,w,b⟩ := negative_four 17 (by decide) r
  change schur (pad T25 r) l < 0 at b
  refine ⟨l,p,?_,w,b⟩
  by_contra! he
  linarith [h l p (by omega)]
end Bonsai.Face
