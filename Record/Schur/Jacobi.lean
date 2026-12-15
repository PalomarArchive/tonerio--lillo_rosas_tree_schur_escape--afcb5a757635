module

public import Record.Schur.Vacuum

@[expose] public section

/-! The ordinary row-indexed Jacobi–Trudi determinant, not its Frobenius
reformulation. Right multiplication by the reciprocal Toeplitz matrix
isolates the complementary minors; Vacuum supplies the signs. -/
noncomputable section
namespace Bonsai.JT
open MvPolynomial Finset
variable {l : List ℕ} {n : ℕ}

def rows (l : List ℕ) (N : ℕ) : Matrix (Fin N) (Fin N) Sym :=
  Matrix.of fun i j => part H (row l i+j.val) i

def schurPoly (l : List ℕ) : Sym := (rows l l.length).det

def reciprocal (n : ℕ) : Matrix (Fin n) (Fin n) Sym := Matrix.of fun i j => part E j i

theorem det_reciprocal (n : ℕ) : (reciprocal n).det = 1 := by
  induction n with
  | zero => exact Matrix.det_isEmpty
  | succ n ih =>
    rw [Matrix.det_succ_column_zero, sum_eq_single 0]
    · have sub : (reciprocal (n+1)).submatrix (0 : Fin (n+1)).succAbove Fin.succ =
          reciprocal n := by
        ext i j
        simp [reciprocal,part]
      rw [sub,ih]; simp [reciprocal,part]
    · intro i _ hi
      simp [reciprocal,part,hi]
    · simp

def convRow (r i j : ℕ) : Sym := ∑ k ∈ range (j+1), part H (r+k) i * E (j-k)

theorem reduce_entry (l : List ℕ) (i j : Fin n) :
    (rows l n * reciprocal n) i j = convRow (row l i) i j := by
  rw [Matrix.mul_apply]
  simp only [rows, reciprocal,Matrix.of_apply]
  rw [← Finset.sum_range (n := n) (fun k => part H (row l i+k) i * part E j k)]
  have le : range (j.val+1) ⊆ range n := range_mono j.isLt
  rw [← sum_subset le (show ∀ k ∈ range n, k ∉ range (j.val+1) →
      part H (row l i+k) i * part E j k = 0 from by
        intro k _ hk
        have : ¬ k ≤ j.val := by simpa [Nat.lt_succ_iff] using hk
        simp only [part,ite_eq_right this,mul_zero])]
  apply sum_congr rfl
  intro k hk
  simp only [part,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem vacuum_entry (r i j : ℕ) (le : r ≤ i) :
    convRow r i j = if i-r = j then 1 else 0 := by
  have e : convRow r i j = conv (fun k => part H k (i-r)) E j := by
    apply sum_congr rfl
    intro k _
    simp only [part,show i ≤ r+k ↔ i-r ≤ k by omega,show r+k-i = k-(i-r) by omega]
  rw [e,conv_shift,part]
  simp only [inverse]
  split_ifs <;> first | rfl | omega

theorem active_entry (r i j : ℕ) (lt : i < r) :
    (-1:Sym)^j * convRow r i j = slot (r-(i+1)) j 0 0 := by
  let a := r-(i+1)
  have e : core a j 0 0 + convRow r i j = 0 := by
    -- Split the n+1 terms at a+1, with n = a+j+1.
    have f := inverse (a+1+j)
    rw [ite_eq_right (by omega),conv,show a+1+j+1 = a+1+(j+1) by omega,sum_range_add] at f
    rw [← f]
    congr 1
    · apply sum_congr rfl
      intro k hk
      rw [part_zero,part_zero]
      have := mem_range.mp hk
      rw [show j+1+(a-k) = a+1+j-k by omega]
    · apply sum_congr rfl
      intro k _
      rw [part,ite_eq_left (by omega),show r+k-i = a+1+k by unfold a; omega,
        show a+1+j-(a+1+k) = j-k by omega]
  rw [eq_neg_of_add_eq_zero_right e,slot]
  change _ = C ((-1:ℚ)^(j+1+0))*core a j 0 0
  rw [add_zero,map_pow,map_neg,map_one,pow_succ]
  ring

def splitRows (l : List ℕ) : Fin (rank l) ⊕ Fin (l.length - rank l) ≃ Fin l.length :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (rank_le l)))

theorem split_left (l : List ℕ) (i : Fin (rank l)) : (splitRows l (.inl i)).val = i.val := by
  simp [splitRows]
theorem split_right (l : List ℕ) (i : Fin (l.length-rank l)) :
    (splitRows l (.inr i)).val = rank l + i.val := by simp [splitRows]

def normal (l : List ℕ) := signedCols l (rows l l.length * reciprocal l.length)

theorem normal_active (p : PartitionOf n l) (i j : Fin l.length)
    (hi : i.val < rank l) (hj : j.val < rank l) :
    normal l i j = slot (row l i-(i.val+1)) (column l j-(j.val+1)) 0 0 := by
  simp only [normal,signedCols,Matrix.of_apply,reduce_entry,sgn,ite_eq_left hj]
  rw [Units.val_pow_eq_pow_val,Int.cast_pow,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,
      site_top hj,active_entry _ _ _ ((in_rank p.2.1 _).mp hi)]

theorem normal_vacuum (p : PartitionOf n l) (i j : Fin l.length) (hi : rank l ≤ i.val) :
    normal l i j = if i = j then 1 else 0 := by
  have le : row l i ≤ i.val := not_lt.mp fun t => (not_lt.mpr hi) ((in_rank p.2.1 _).mpr t)
  simp only [normal,signedCols,Matrix.of_apply,reduce_entry,vacuum_entry _ _ _ le]
  simp only [← site_bot hi,Fin.val_inj,(site_inj p).eq_iff]
  by_cases e : i = j
  · subst j; simp [sgn,not_lt.mpr hi]
  · simp [e]

theorem normal_det (p : PartitionOf n l) :
    (normal l).det = gi (arms (rank l) l) (legs (rank l) l) 0 := by
  let e := splitRows l
  let top := mat (arms (rank l) l) (legs (rank l) l) 0
  let right := Matrix.of fun (i : Fin (rank l)) (j : Fin (l.length-rank l)) =>
    normal l (e (.inl i)) (e (.inr j))
  have eq : (normal l).submatrix e e = Matrix.fromBlocks top right 0 1 := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rw [Matrix.submatrix_apply,normal_active p _ _ (by rw [split_left]; exact i.isLt)
          (by rw [split_left]; exact j.isLt)]
        simp only [e,split_left]; rfl
      | inr => rfl
    | inr i =>
      rw [Matrix.submatrix_apply,normal_vacuum p _ _ (by rw [split_right]; omega)]
      cases j <;> simp [e.injective.eq_iff,Matrix.one_apply]
  rw [← Matrix.det_submatrix_equiv_self e, eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,mul_one]
  rfl

/-- Ordinary row Jacobi–Trudi is the Giambelli polynomial of the shipped hooks. -/
theorem JT_identity (p : PartitionOf n l) :
    schurPoly l = gi (arms (rank l) l) (legs (rank l) l) 0 := by
  rw [← normal_det p, normal, signed_det p,Matrix.det_mul,det_reciprocal,mul_one]
  rfl

theorem character_jacobi (p : PartitionOf n l) (μ : List ℕ) (hp : ∀ j ∈ μ, 0 < j) :
    character l μ = hall μ (schurPoly l) := by
  rw [JT_identity p,character_gi l μ hp]

theorem schur_jacobi {h : ℕ} (F : Forest h) (p : PartitionOf n l) :
    schur F l = R F (fun μ => hall μ (schurPoly l)) := by
  apply Moves.R_congr
  intro μ hp
  exact character_jacobi p μ hp
end Bonsai.JT
