module

public import Record.Schur.HookHall
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! A finite beta-set/complement argument with all permutation signs. The
first d sites are the holes in *decreasing* order b_j. The remaining sites
are the occupied vacuum rows i − λ_i in increasing order (zero-based). -/
noncomputable section
namespace Bonsai.JT
open Finset Equiv Moves
variable {l : List ℕ} {n i j : ℕ}

theorem row_mono (h : l.Pairwise (· ≥ ·)) (le : i ≤ j) : row l j ≤ row l i := by
  rcases le.eq_or_lt with e|lt
  · rw [e]
  by_cases p : 0 < row l j
  · exact row_order _ h _ _ lt p
  · omega

theorem count_column (h : l.Pairwise (· ≥ ·)) (i j : ℕ) :
    j < column l i ↔ i < row l j := by
  induction l generalizing j with
  | nil => simp [column,row]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
    by_cases e : i < a
    · cases j with
      | zero => simp [row,column,e]
      | succ j =>
        have hs : row (a::l) (j+1) = row l j := by simp [row]
        rw [hs,← ih hl j]; simp [column,e]
    · have z : column l i = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        have := ha x hx
        simp only [decide_eq_true_eq]; omega
      have r := row_mono h (Nat.zero_le j)
      rw [show row (a::l) 0 = a by rfl] at r
      have u : column (a::l) i = 0 := by
        rw [column,List.countP_cons]; change column l i + _ = 0; simp [e,z]
      rw [u]; omega

theorem diag_back (h : l.Pairwise (· ≥ ·)) {t i : ℕ} (p : i+t < row l i) :
    i < diagonal t l := by
  induction l generalizing i t with
  | nil => simp [row] at p
  | cons a l ih =>
    have e := row_mono h (Nat.zero_le i)
    rw [show row (a::l) 0 = a by rfl] at e
    have ha : t < a := by omega
    rw [diagonal,ite_eq_left ha]
    cases i with
    | zero => omega
    | succ i =>
      rw [show row (a::l) (i+1) = row l i by simp [row]] at p
      exact Nat.succ_lt_succ (ih (List.pairwise_cons.mp h).2 (by omega))

theorem in_rank (h : l.Pairwise (· ≥ ·)) (i : ℕ) : i < rank l ↔ i < row l i :=
  ⟨fun p => by simpa using diag_row l i 0 p,fun p => diag_back h (t := 0) (by simpa)⟩

theorem rank_le (l : List ℕ) : rank l ≤ l.length := by
  have bd (s : List ℕ) (i : ℕ) : diagonal i s ≤ s.length := by
    induction s generalizing i with
    | nil => simp [diagonal]
    | cons a s ih => simp only [diagonal,List.length_cons]; specialize ih (i+1); split <;> omega
  exact bd l 0

def site (l : List ℕ) (i : Fin l.length) : Fin l.length :=
  if i.val < rank l then ⟨column l i - (i.val+1),by
    have h : column l i ≤ l.length := List.countP_le_length
    omega⟩ else ⟨i.val-row l i,by omega⟩

variable {u v : Fin l.length}

theorem site_top (h : u.val < rank l) : (site l u).val = column l u - (u.val+1) := by
  rw [site,ite_eq_left h]

theorem site_bot (h : rank l ≤ u.val) : (site l u).val = u.val - row l u := by
  rw [site,ite_eq_right (not_lt.mpr h)]

theorem site_down (p : PartitionOf n l) (lt : u < v) (hv : v.val < rank l) : site l v < site l u := by
  have hu : u.val < rank l := lt_trans lt hv
  change (site l v).val < (site l u).val
  rw [site_top hv,site_top hu]
  exact (sorted p).2 (show (⟨u.val,hu⟩:Fin (rank l)) < ⟨v.val,hv⟩ from lt)

theorem site_up (p : PartitionOf n l) (lt : u < v) (hu : rank l ≤ u.val) : site l u < site l v := by
  have h : u.val < v.val := lt
  have lo : row l u ≤ u.val := not_lt.mp fun t => (not_lt.mpr hu) ((in_rank p.2.1 _).mpr t)
  have hi := row_mono p.2.1 h.le
  change (site l u).val < (site l v).val
  rw [site_bot hu,site_bot (by omega)]
  omega

theorem site_disjoint (p : PartitionOf n l) (hu : u.val < rank l) (hv : rank l ≤ v.val) :
    site l u ≠ site l v := by
  have a := (count_column p.2.1 u u).mpr ((in_rank p.2.1 _).mp hu)
  have b : row l v ≤ v.val := not_lt.mp fun t => (not_lt.mpr hv) ((in_rank p.2.1 _).mpr t)
  have c := count_column p.2.1 u v
  intro e
  have g := congrArg Fin.val e
  rw [site_top hu,site_bot hv] at g
  omega

theorem site_inj (p : PartitionOf n l) : Function.Injective (site l) := by
  have aux {u v : Fin l.length} (lt : u < v) : site l u ≠ site l v := by
    by_cases h : v.val < rank l
    · exact (site_down p lt h).ne'
    by_cases h' : u.val < rank l
    · exact site_disjoint p h' (not_lt.mp h)
    · exact (site_up p lt (not_lt.mp h')).ne
  intro i j eq
  rcases lt_trichotomy i j with lt|e|gt
  · exact (aux lt eq).elim
  · exact e
  · exact (aux gt eq.symm).elim

def perm (p : PartitionOf n l) : Perm (Fin l.length) :=
  Equiv.ofBijective (site l) (Finite.injective_iff_bijective.mp (site_inj p))

theorem perm_eq (p : PartitionOf n l) (i : Fin l.length) : perm p i = site l i := rfl

def sgn (l : List ℕ) (i : Fin l.length) : ℤˣ :=
  if i.val < rank l then (-1)^(site l i).val else 1

theorem sign_vacuum (p : PartitionOf n l) : (perm p).sign = ∏ i, sgn l i := by
  rw [Perm.sign_eq_prod_prod_Ioi]
  apply prod_congr rfl
  intro i _
  change (∏ j ∈ Ioi i, if site l i < site l j then (1 : ℤˣ) else -1) = sgn l i
  unfold sgn
  by_cases h : i.val < rank l
  · rw [ite_eq_left h,prod_ite (p := fun j => site l i < site l j) (fun _ => (1 : ℤˣ)) (fun _ => -1),prod_const_one,one_mul,prod_const]
    have hc : ((Ioi i).filter fun j => ¬site l i < site l j).card = (site l i).val := by
      rw [← Fin.card_Iio]
      apply card_bijective (site l) (Finite.injective_iff_bijective.mp (site_inj p))
      intro j
      rw [mem_filter,mem_Ioi,mem_Iio]
      constructor
      · rintro ⟨lt,ne⟩
        exact lt_of_le_of_ne (not_lt.mp ne) (fun e => lt.ne ((site_inj p e).symm))
      · intro lt
        refine ⟨?_,lt.not_gt⟩
        rcases lt_trichotomy i j with e|e|e
        · exact e
        · subst j; exact (lt_irrefl _ lt).elim
        · exact (lt.not_gt (site_down p e h)).elim
    rw [hc]
  · rw [ite_eq_right h]
    apply prod_eq_one
    intro j hj
    exact ite_eq_left (site_up p (mem_Ioi.mp hj) (not_lt.mp h))

def signedCols (l : List ℕ) (M : Matrix (Fin l.length) (Fin l.length) Sym) :=
  Matrix.of fun i j => ((sgn l j).val:Sym) * M i (site l j)

theorem signed_det (p : PartitionOf n l) (M : Matrix (Fin l.length) (Fin l.length) Sym) :
    (signedCols l M).det = M.det := by
  change (Matrix.of fun i j => ((sgn l j).val:Sym) * (M.submatrix id (perm p)) i j).det = _
  rw [Matrix.det_mul_row, Matrix.det_permute',sign_vacuum,← mul_assoc]
  let c : ℤˣ →* Sym := (Int.castRingHom Sym).toMonoidHom.comp (Units.coeHom ℤ)
  change (∏ i, c (sgn l i)) * c (∏ i, sgn l i) * M.det = M.det
  rw [← map_prod,← map_mul,Int.units_mul_self,map_one,one_mul]
end Bonsai.JT
