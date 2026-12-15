module

public import Record.Broom.Symmetry

/-! Strict Frobenius coordinates of partitions. -/

@[expose] public section
namespace Bonsai.Moves

variable {l : List ℕ} {n : ℕ}

theorem diag_row (l : List ℕ) (i t : ℕ) (hi : i < diagonal t l) :
    i+t < row l i := by
  induction l generalizing i t with
  | nil => simp [diagonal] at hi
  | cons x l ih =>
    rw [diagonal] at hi
    split at hi
    · rename_i h
      cases i with
      | zero => exact (show 0+t < x by omega)
      | succ i =>
        change i+1+t < row l i
        have := ih i (t+1) (by omega)
        omega
    · omega

theorem row_mem (l : List ℕ) (i : ℕ) (h : 0 < row l i) : row l i ∈ l := by
  by_cases b : i < l.length
  · rw [row, List.getElem?_eq_getElem b, Option.getD_some]
    exact List.getElem_mem b
  · simp [row, List.getElem?_eq_none (le_of_not_gt b)] at h

theorem row_order (l : List ℕ) (p : l.Pairwise (· ≥ ·)) (i j : ℕ)
    (ij : i < j) (h : 0 < row l j) : row l j ≤ row l i := by
  induction l generalizing i j with
  | nil => simp [row] at h
  | cons x l ih =>
    rw [List.pairwise_cons] at p
    cases j with
    | zero => omega
    | succ j =>
      change 0 < row l j at h
      cases i with
      | zero => exact p.1 _ (row_mem l j h)
      | succ i => exact ih p.2 i j (by omega) h

private theorem col_order (l : List ℕ) (i j : ℕ) (h : i < j) : column l j ≤ column l i := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    unfold column at ih ⊢
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs <;> omega

private theorem col_high (l : List ℕ) (p : l.Pairwise (· ≥ ·)) (i k : ℕ) (h : k < row l i) :
    i < column l k := by
  induction l generalizing i with
  | nil => simp [row] at h
  | cons x l ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp p
    cases i with
    | zero =>
      change k < x at h
      simp [column, h]
    | succ i =>
      change k < row l i at h
      have t := ih q i h
      have u : k < x := lt_of_lt_of_le h (p _ (row_mem l i (by omega)))
      unfold column at t ⊢
      simp [u,t]

theorem sorted (p : PartitionOf n l) :
    StrictAnti (arms (rank l) l) ∧ StrictAnti (legs (rank l) l) := by
  constructor <;> intro i j ij
  · have h := diag_row l j.val 0 j.isLt
    have := row_order l p.2.1 i.val j.val ij (by omega)
    unfold arms
    omega
  · have h := diag_row l j.val 0 j.isLt
    have q := col_high l p.2.1 j.val j.val h
    have := col_order l i.val j.val ij
    unfold legs
    omega

theorem singleton_sorted (a : Vec 1) : StrictAnti a := by
  intro i j h; omega

theorem double_sorted {a b : ℕ} (h : b < a) : StrictAnti ![a,b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact h | exact absurd hij (by decide)

theorem vector₁ (a : Vec 1) : a = ![a 0] := by funext i; fin_cases i; rfl

theorem vector₂ (a : Vec 2) : a = ![a 0,a 1] := by funext i; fin_cases i <;> rfl

private theorem count_ones (b : ℕ) :
    List.countP (fun a : ℕ => decide (0 < a)) (List.replicate b 1) = b := by
  induction b <;> simp_all [List.replicate_succ]

theorem row_witness (a b : ℕ) (F : Forest n) :
    schur F ((a+1) :: List.replicate b 1) = spectrum F 1 ![a] ![b] := by
  have rk : rank ((a+1) :: List.replicate b 1) = 1 := by
    cases b <;> simp [rank, diagonal, List.replicate_succ]
  have aa : arms 1 ((a+1) :: List.replicate b 1) = ![a] := by
    funext i; fin_cases i; simp [arms, row]
  have bb : legs 1 ((a+1) :: List.replicate b 1) = ![b] := by
    funext i; fin_cases i; simp [legs, column, count_ones]
  change spectrum F _ (arms _ _) (legs _ _) = _
  rw [rk, aa, bb]

theorem elbow_witness (a b : ℕ) (F : Forest n) :
    schur F ((a+2) :: 2 :: List.replicate b 1) = spectrum F 2 ![a+1,0] ![b+1,0] := by
  have rk : rank ((a+2) :: 2 :: List.replicate b 1) = 2 := by
    cases b <;> simp [rank, diagonal, List.replicate_succ]
  have aa : arms 2 ((a+2) :: 2 :: List.replicate b 1) = ![a+1,0] := by
    funext i; fin_cases i <;> simp [arms, row]
  have bb : legs 2 ((a+2) :: 2 :: List.replicate b 1) = ![b+1,0] := by
    funext i; fin_cases i <;> simp [legs, column, count_ones]
  change spectrum F _ (arms _ _) (legs _ _) = _
  rw [rk, aa, bb]

end Bonsai.Moves
