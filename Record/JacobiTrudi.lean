module

public import Record.Broom.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Classical Row-Indexed Jacobi–Trudi Bridge

Proves that `Bonsai.character l μ` (defined via Frobenius–Giambelli hook minors in
`Record.Definitions`) equals the Hall pairing of `p_μ` against the classical row-indexed
Jacobi–Trudi determinant `det_{i,j} (h_{λ_i - i + j})` in `Λ_ℚ = ℚ[p_1, p_2, ...]`,
and lifts this to `Bonsai.schur F l`.

Proof architecture:
1. Partition / Maya-diagram bijection `{b_j} ⊔ {i - λ_i} = {0, ..., N-1}` and its exact sign.
2. General `CommRing` Toeplitz-inverse matrix factorization `J_N * E_N`:
   vacuum rows `i ≥ rank l` diagonalize to standard basis vectors `e_{i - λ_i}`,
   active rows `i < rank l` reduce to `(-1)^{b_j} s_{(a_i | b_j)}`, giving
   `giambelli = jacobiTrudi` in any commutative ring with `H(t) E(-t) = 1`.
3. Complete and elementary symmetric polynomials `hSym`, `eSym` in `MvPolynomial ℕ ℚ` via
   Newton's power-sum recurrences, satisfying `DualHE hSym eSym`.
4. Hall derivation `D_k = k ∂/∂p_k`, Hall pairing `hallPair`, symmetric bilinear Hall inner
   product `hallInner`, and the exact bridge to `Bonsai.character` and `Bonsai.schur`.
-/

@[expose] public section
noncomputable section

namespace Bonsai.JacobiTrudi

open Bonsai

/-! ## Section 1: Partition Combinatorics and the Maya-Diagram Permutation -/

theorem row_mono {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) {i j : ℕ} (hij : i ≤ j) :
    row l j ≤ row l i := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · by_cases h0 : 0 < row l j
    · exact Moves.row_order l hp i j hlt h0
    · omega

theorem col_mono (l : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    column l j ≤ column l i := by
  induction l with
  | nil => exact le_rfl
  | cons x t ih =>
    unfold column at ih ⊢
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs <;> omega

theorem col_le_length (l : List ℕ) (j : ℕ) : column l j ≤ l.length :=
  List.countP_le_length

theorem row_gt_iff_col_gt {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) (i j : ℕ) :
    j < row l i ↔ i < column l j := by
  induction l generalizing i with
  | nil => simp [row, column]
  | cons a t ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    cases i with
    | zero =>
      change j < a ↔ 0 < column (a :: t) j
      unfold column
      simp only [List.countP_cons, decide_eq_true_eq]
      by_cases hja : j < a
      · simp [hja]
      · have hzero : t.countP (fun x => decide (j < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have := hhead x hx
          simp [show ¬ j < x by omega]
        simp [hja, hzero]
    | succ i =>
      change j < row t i ↔ i + 1 < column (a :: t) j
      unfold column
      simp only [List.countP_cons, decide_eq_true_eq]
      by_cases hja : j < a
      · simp only [hja, ↓reduceIte]
        rw [ih htail i]
        unfold column
        omega
      · have hzero : t.countP (fun x => decide (j < x)) = 0 := by
          rw [List.countP_eq_zero]
          intro x hx
          have := hhead x hx
          simp [show ¬ j < x by omega]
        have hrow : row t i ≤ j := by
          by_cases h0 : 0 < row t i
          · have := hhead (row t i) (Moves.row_mem t i h0)
            omega
          · omega
        simp [hja, hzero, show ¬ j < row t i by omega]

theorem diag_le_col_zero {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) :
    rank l ≤ column l 0 := by
  cases h : rank l with
  | zero => exact Nat.zero_le _
  | succ d =>
    have hlt : d < rank l := by omega
    have hr : d < row l d := by simpa using Moves.diag_row l d 0 hlt
    have hc : d < column l 0 := (row_gt_iff_col_gt hp d 0).mp (by omega)
    omega

theorem diag_row_le {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) (t i : ℕ)
    (hi : diagonal t l ≤ i) : row l i ≤ i + t := by
  induction l generalizing t i with
  | nil => simp [row]
  | cons a l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    rw [diagonal] at hi
    split_ifs at hi with hta
    · cases i with
      | zero => omega
      | succ i =>
        change row l i ≤ i + 1 + t
        have := ih htail (t + 1) i (by omega)
        omega
    · have hle : row (a :: l) i ≤ a := row_mono (List.pairwise_cons.mpr ⟨hhead, htail⟩) (Nat.zero_le i)
      omega

theorem rank_le_row_le {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) {i : ℕ}
    (hi : rank l ≤ i) : row l i ≤ i := by
  simpa using diag_row_le hp 0 i hi

theorem lt_rank_lt_row {l : List ℕ} {i : ℕ} (hi : i < rank l) : i < row l i := by
  simpa using Moves.diag_row l i 0 hi

theorem lt_rank_lt_col {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) {i : ℕ} (hi : i < rank l) :
    i < column l i :=
  (row_gt_iff_col_gt hp i i).mp (lt_rank_lt_row hi)

theorem legs_strictAnti {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) :
    StrictAnti (legs (rank l) l) := by
  intro i j hij
  have hc := lt_rank_lt_col hp j.isLt
  have hmono := col_mono l (le_of_lt hij)
  unfold legs
  omega

/-- The Maya-diagram map on `Fin N`: sends `j < rank l` to leg `b_j = λ'_j - (j + 1)`,
and `i ≥ rank l` to vacuum column `i - λ_i`. -/
def mayaFun (l : List ℕ) (N : ℕ) (hp : l.Pairwise (· ≥ ·)) (hN : column l 0 ≤ N)
    (x : Fin N) : Fin N :=
  if hx : x.val < rank l then
    ⟨column l x.val - (x.val + 1), by
      have h1 := lt_rank_lt_col hp hx
      have h2 := col_mono l (Nat.zero_le x.val)
      omega⟩
  else
    ⟨x.val - row l x.val, by omega⟩

theorem mayaFun_injective (l : List ℕ) (N : ℕ) (hp : l.Pairwise (· ≥ ·)) (hN : column l 0 ≤ N) :
    Function.Injective (mayaFun l N hp hN) := by
  intro x y hxy
  have hval : (mayaFun l N hp hN x).val = (mayaFun l N hp hN y).val := congrArg Fin.val hxy
  unfold mayaFun at hval
  split_ifs at hval with hx hy hy
  · dsimp only at hval
    have hcx := lt_rank_lt_col hp hx
    have hcy := lt_rank_lt_col hp hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have := col_mono l (le_of_lt hlt)
      omega
    · rfl
    · have := col_mono l (le_of_lt hgt)
      omega
  · dsimp only at hval
    have hcx := lt_rank_lt_col hp hx
    have hry := rank_le_row_le hp (Nat.le_of_not_lt hy)
    have hsum : column l x.val + row l y.val = x.val + y.val + 1 := by omega
    by_cases hgt : x.val < row l y.val
    · have := (row_gt_iff_col_gt hp y.val x.val).mp hgt
      omega
    · have : ¬ y.val < column l x.val := fun h => hgt ((row_gt_iff_col_gt hp y.val x.val).mpr h)
      omega
  · dsimp only at hval
    have hcy := lt_rank_lt_col hp hy
    have hrx := rank_le_row_le hp (Nat.le_of_not_lt hx)
    have hsum : column l y.val + row l x.val = y.val + x.val + 1 := by omega
    by_cases hgt : y.val < row l x.val
    · have := (row_gt_iff_col_gt hp x.val y.val).mp hgt
      omega
    · have : ¬ x.val < column l y.val := fun h => hgt ((row_gt_iff_col_gt hp x.val y.val).mpr h)
      omega
  · dsimp only at hval
    have hrx := rank_le_row_le hp (Nat.le_of_not_lt hx)
    have hry := rank_le_row_le hp (Nat.le_of_not_lt hy)
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have := row_mono hp (le_of_lt hlt)
      omega
    · rfl
    · have := row_mono hp (le_of_lt hgt)
      omega

def mayaPerm (l : List ℕ) (N : ℕ) (hp : l.Pairwise (· ≥ ·)) (hN : column l 0 ≤ N) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective (mayaFun l N hp hN)
    (Finite.injective_iff_bijective.mp (mayaFun_injective l N hp hN))

theorem mayaPerm_apply_lt (l : List ℕ) (N : ℕ) (hp : l.Pairwise (· ≥ ·)) (hN : column l 0 ≤ N)
    (x : Fin N) (hx : x.val < rank l) :
    (mayaPerm l N hp hN x).val = column l x.val - (x.val + 1) := by
  simp [mayaPerm, mayaFun, hx]

theorem mayaPerm_apply_ge (l : List ℕ) (N : ℕ) (hp : l.Pairwise (· ≥ ·)) (hN : column l 0 ≤ N)
    (x : Fin N) (hx : rank l ≤ x.val) :
    (mayaPerm l N hp hN x).val = x.val - row l x.val := by
  simp [mayaPerm, mayaFun, Nat.not_lt.mpr hx]

private theorem strictMono_perm_eq_one {N : ℕ} (τ : Equiv.Perm (Fin N)) (h : StrictMono τ) :
    τ = 1 := by
  have hle : ∀ x : Fin N, x.val ≤ (τ x).val := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < N := by omega
      have h1 := ih hk'
      have h2 : τ ⟨k, hk'⟩ < τ ⟨k + 1, hk⟩ := h (show (⟨k, hk'⟩ : Fin N) < ⟨k + 1, hk⟩ by
        simp [Fin.lt_def])
      rw [Fin.lt_def] at h2
      dsimp only at h1 ⊢
      omega
  have hinv : StrictMono τ.symm := by
    intro a b hab
    by_contra hnot
    have hle' : τ.symm b ≤ τ.symm a := le_of_not_gt hnot
    have := h.monotone hle'
    simp only [Equiv.apply_symm_apply] at this
    exact not_le_of_gt hab this
  have hle_inv : ∀ x : Fin N, x.val ≤ (τ.symm x).val := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < N := by omega
      have h1 := ih hk'
      have h2 : τ.symm ⟨k, hk'⟩ < τ.symm ⟨k + 1, hk⟩ := hinv (show (⟨k, hk'⟩ : Fin N) < ⟨k + 1, hk⟩ by
        simp [Fin.lt_def])
      rw [Fin.lt_def] at h2
      dsimp only at h1 ⊢
      omega
  ext x
  have h1 := hle x
  have h2 := hle_inv (τ x)
  rw [Equiv.symm_apply_apply] at h2
  exact le_antisymm h2 h1

private theorem decomposeFin_symm_zero_one {M : ℕ} :
    Equiv.Perm.decomposeFin.symm ((0 : Fin (M + 1)), (1 : Equiv.Perm (Fin M))) = 1 := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

private theorem decomposeFin_symm_zero_mul {M : ℕ} (e₁ e₂ : Equiv.Perm (Fin M)) :
    Equiv.Perm.decomposeFin.symm ((0 : Fin (M + 1)), e₁ * e₂) =
      Equiv.Perm.decomposeFin.symm (0, e₁) * Equiv.Perm.decomposeFin.symm (0, e₂) := by
  ext i
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

private theorem decomposeFin_symm_zero_swap {M : ℕ} (x y : Fin M) :
    Equiv.Perm.decomposeFin.symm ((0 : Fin (M + 1)), Equiv.swap x y) =
      Equiv.swap x.succ y.succ := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
  | succ j =>
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      Equiv.swap_apply_def, Fin.succ_inj]
    split_ifs <;> rfl

private theorem sign_decomposeFin_symm_zero {M : ℕ} (e : Equiv.Perm (Fin M)) :
    Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm ((0 : Fin (M + 1)), e)) = Equiv.Perm.sign e := by
  induction e using Equiv.Perm.swap_induction_on with
  | one => rw [decomposeFin_symm_zero_one, map_one, map_one]
  | swap_mul f x y hne ih =>
    rw [decomposeFin_symm_zero_mul, decomposeFin_symm_zero_swap, map_mul, map_mul, ih,
      Equiv.Perm.sign_swap hne, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hne)]

private theorem cycleRange_lt_val {M : ℕ} {b u : Fin (M + 1)} (hu : u < b) :
    (b.cycleRange u).val = u.val + 1 := by
  rw [Fin.cycleRange_of_lt hu]
  rw [Fin.lt_def] at hu
  have hlt : u.val + 1 < M + 1 := by omega
  change (u.val + 1 % (M + 1)) % (M + 1) = u.val + 1
  rw [Nat.mod_eq_of_lt (show 1 < M + 1 by omega), Nat.mod_eq_of_lt hlt]

private theorem cycleRange_strictMono_ne {M : ℕ} (b : Fin (M + 1)) {u v : Fin (M + 1)}
    (hu : u ≠ b) (hv : v ≠ b) (huv : u < v) :
    b.cycleRange u < b.cycleRange v := by
  rw [Fin.lt_def]
  rcases lt_or_gt_of_ne hu with hub | hbu
  · rw [cycleRange_lt_val hub]
    rcases lt_or_gt_of_ne hv with hvb | hbv
    · rw [cycleRange_lt_val hvb]
      rw [Fin.lt_def] at huv
      omega
    · rw [Fin.cycleRange_of_gt hbv]
      rw [Fin.lt_def] at hub hbv
      omega
  · have hbv : b < v := lt_trans hbu huv
    rw [Fin.cycleRange_of_gt hbu, Fin.cycleRange_of_gt hbv]
    exact huv

theorem perm_sign_split {N d : ℕ} (hd : d ≤ N) (τ : Equiv.Perm (Fin N))
    (hdec : ∀ i j : Fin N, i < j → j.val < d → τ j < τ i)
    (hinc : ∀ i j : Fin N, d ≤ i.val → i < j → τ i < τ j) :
    Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (∑ j : Fin d, (τ ⟨j.val, by omega⟩).val) := by
  induction d generalizing N with
  | zero =>
    have hmono : StrictMono τ := fun i j hij => hinc i j (Nat.zero_le _) hij
    rw [strictMono_perm_eq_one τ hmono, map_one]
    simp
  | succ d ih =>
    cases N with
    | zero => omega
    | succ M =>
      let b₀ : Fin (M + 1) := τ 0
      let σ : Equiv.Perm (Fin (M + 1)) := b₀.cycleRange * τ
      have hσ0 : σ 0 = 0 := by
        simp [σ, b₀, Fin.cycleRange_self]
      rcases hdecFin : Equiv.Perm.decomposeFin σ with ⟨p, τ'⟩
      have hσ_eq : σ = Equiv.Perm.decomposeFin.symm (p, τ') := by
        rw [← hdecFin, Equiv.symm_apply_apply]
      have hp0 : p = 0 := by
        have := congrArg (fun f => f 0) hσ_eq
        rw [hσ0, Equiv.Perm.decomposeFin_symm_apply_zero] at this
        exact this.symm
      subst hp0
      have hσ_succ : ∀ x : Fin M, σ x.succ = (τ' x).succ := by
        intro x
        rw [hσ_eq, Equiv.Perm.decomposeFin_symm_apply_succ]
        simp
      have hτ'_lt : ∀ x y : Fin M, τ' x < τ' y ↔ τ x.succ < τ y.succ := by
        intro x y
        have hx : τ x.succ ≠ b₀ := fun h => Fin.succ_ne_zero x (τ.injective h)
        have hy : τ y.succ ≠ b₀ := fun h => Fin.succ_ne_zero y (τ.injective h)
        constructor
        · intro hxy
          by_contra hnot
          rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hgt
          · exact ne_of_lt hxy (Fin.succ_injective _ (by
              have := τ.injective heq
              have := Fin.succ_injective _ this
              subst this; rfl))
          · have h1 : σ y.succ < σ x.succ := cycleRange_strictMono_ne b₀ hy hx hgt
            rw [hσ_succ, hσ_succ, Fin.succ_lt_succ_iff] at h1
            exact not_lt_of_gt h1 hxy
        · intro hxy
          have h1 : σ x.succ < σ y.succ := cycleRange_strictMono_ne b₀ hx hy hxy
          rwa [hσ_succ, hσ_succ, Fin.succ_lt_succ_iff] at h1
      have hdec' : ∀ i j : Fin M, i < j → j.val < d → τ' j < τ' i := by
        intro i j hij hj
        rw [hτ'_lt]
        exact hdec i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) (by simp; omega)
      have hinc' : ∀ i j : Fin M, d ≤ i.val → i < j → τ' i < τ' j := by
        intro i j hi hij
        rw [hτ'_lt]
        exact hinc i.succ j.succ (by simp; omega) (Fin.succ_lt_succ_iff.mpr hij)
      have hih := ih (by omega : d ≤ M) τ' hdec' hinc'
      have hsign_σ : Equiv.Perm.sign σ = Equiv.Perm.sign τ' := by
        rw [hσ_eq, sign_decomposeFin_symm_zero]
      have hval_j : ∀ j : Fin d, (τ' ⟨j.val, by omega⟩).val = (τ ⟨j.val + 1, by omega⟩).val := by
        intro j
        have hlt_b : τ ⟨j.val + 1, by omega⟩ < b₀ :=
          hdec 0 ⟨j.val + 1, by omega⟩ (by simp [Fin.lt_def]) (by dsimp; omega)
        have h1 : (σ (⟨j.val, by omega⟩ : Fin M).succ).val = (τ' ⟨j.val, by omega⟩).val + 1 := by
          rw [hσ_succ]; rfl
        have h2 : (σ (⟨j.val, by omega⟩ : Fin M).succ).val = (τ ⟨j.val + 1, by omega⟩).val + 1 := by
          change (b₀.cycleRange (τ ⟨j.val + 1, by omega⟩)).val = _
          exact cycleRange_lt_val hlt_b
        omega
      have hsum : (∑ j : Fin (d + 1), (τ ⟨j.val, by omega⟩).val) =
          b₀.val + ∑ j : Fin d, (τ' ⟨j.val, by omega⟩).val := by
        rw [Fin.sum_univ_succ]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact (hval_j j).symm
      have hmul : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ b₀.val * Equiv.Perm.sign τ := by
        rw [show σ = b₀.cycleRange * τ from rfl, map_mul, Fin.sign_cycleRange]
      rw [hsign_σ, hih] at hmul
      rw [hsum, pow_add]
      have hcancel : (-1 : ℤˣ) ^ b₀.val * ((-1 : ℤˣ) ^ b₀.val * Equiv.Perm.sign τ) =
          (-1 : ℤˣ) ^ b₀.val * (-1 : ℤˣ) ^ (∑ j : Fin d, (τ' ⟨j.val, by omega⟩).val) :=
        congrArg ((-1 : ℤˣ) ^ b₀.val * ·) hmul.symm
      rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul] at hcancel
      exact hcancel

theorem sign_mayaPerm (l : List ℕ) (N : ℕ) (hp : l.Pairwise (· ≥ ·)) (hN : column l 0 ≤ N) :
    Equiv.Perm.sign (mayaPerm l N hp hN) =
      (-1 : ℤˣ) ^ (∑ j : Fin (rank l), legs (rank l) l j) := by
  have hd : rank l ≤ N := le_trans (diag_le_col_zero hp) hN
  have h := perm_sign_split hd (mayaPerm l N hp hN) ?_ ?_
  · rw [h]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact mayaPerm_apply_lt l N hp hN ⟨j.val, by omega⟩ j.isLt
  · intro i j hij hj
    rw [Fin.lt_def, mayaPerm_apply_lt l N hp hN j hj,
      mayaPerm_apply_lt l N hp hN i (lt_trans hij hj)]
    have hcj := lt_rank_lt_col hp hj
    have hmono := col_mono l (le_of_lt hij)
    omega
  · intro i j hi hij
    rw [Fin.lt_def, mayaPerm_apply_ge l N hp hN i hi,
      mayaPerm_apply_ge l N hp hN j (le_trans hi (le_of_lt hij))]
    have hri := rank_le_row_le hp hi
    have hrj := rank_le_row_le hp (le_trans hi (le_of_lt hij))
    have hmono := row_mono hp (le_of_lt hij)
    omega

/-! ## Section 2: General `CommRing` Giambelli = Row-Indexed Jacobi–Trudi -/

/-- Axiomatic relation `H(t) E(-t) = 1` for complete/elementary sequences in any commutative ring. -/
structure DualHE {R : Type*} [CommRing R] (h e : ℤ → R) : Prop where
  h_neg : ∀ z : ℤ, z < 0 → h z = 0
  h_zero : h 0 = 1
  e_neg : ∀ z : ℤ, z < 0 → e z = 0
  e_zero : e 0 = 1
  inv : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ k * h ((n : ℤ) - k) * e k =
    if n = 0 then 1 else 0

/-- Classical `N × N` row-indexed Jacobi–Trudi matrix `h_{λ_i - i + j}`. -/
def jtMatrix {R : Type*} (h : ℤ → R) (l : List ℕ) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => h ((row l i : ℤ) - i.val + j.val)

/-- Frobenius hook Schur entry `s_{(a|b)} = ∑_{u=0}^a (-1)^u h_{a-u} e_{b+1+u}`. -/
def hookElem {R : Type*} [CommRing R] (h e : ℤ → R) (a b : ℕ) : R :=
  ∑ u ∈ Finset.range (a + 1), (-1 : R) ^ u * h ((a : ℤ) - u) * e ((b : ℤ) + 1 + u)

/-- Giambelli hook-determinant matrix in Frobenius coordinates. -/
def giambelliMatrix {R : Type*} [CommRing R] (h e : ℤ → R) (l : List ℕ) :
    Matrix (Fin (rank l)) (Fin (rank l)) R :=
  Matrix.of fun i j => hookElem h e (arms (rank l) l i) (legs (rank l) l j)

/-- Unitriangular upper-triangular Toeplitz matrix `E(k, c) = (-1)^{c-k} e_{c-k}`. -/
private def toeplitzE {R : Type*} [CommRing R] (e : ℤ → R) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun k c =>
    if k.val ≤ c.val then (-1 : R) ^ (c.val - k.val) * e ((c.val - k.val : ℕ) : ℤ) else 0

private theorem toeplitzE_det {R : Type*} [CommRing R] {h e : ℤ → R} (he : DualHE h e) (N : ℕ) :
    (toeplitzE e N).det = 1 := by
  have hut : (toeplitzE e N).IsUpperTriangular := by
    intro i j hij
    simp only [toeplitzE, Matrix.of_apply]
    have hnot : ¬ i.val ≤ j.val := not_le_of_gt hij
    simp [hnot]
  rw [Matrix.det_of_isUpperTriangular hut]
  apply Finset.prod_eq_one
  intro i _
  simp [toeplitzE, he.e_zero]

private theorem jt_mul_toeplitzE_entry {R : Type*} [CommRing R] (h e : ℤ → R)
    (l : List ℕ) (N : ℕ) (i c : Fin N) :
    (jtMatrix h l N * toeplitzE e N) i c =
      ∑ t ∈ Finset.range (c.val + 1),
        (-1 : R) ^ t * h ((row l i : ℤ) - i.val + c.val - t) * e t := by
  rw [Matrix.mul_apply]
  have hsplit : (∑ k : Fin N, jtMatrix h l N i k * toeplitzE e N k c) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val ≤ c.val),
        h ((row l i : ℤ) - i.val + k.val) *
          ((-1 : R) ^ (c.val - k.val) * e ((c.val - k.val : ℕ) : ℤ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    simp only [jtMatrix, toeplitzE, Matrix.of_apply]
    split_ifs <;> ring
  rw [hsplit]
  refine Finset.sum_nbij (fun k : Fin N => c.val - k.val) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
    dsimp only at heq
    ext; omega
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_range] at ht
    refine ⟨⟨c.val - t, by omega⟩, ?_, by dsimp; omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hcast : ((row l i : ℤ) - i.val + k.val) =
        (row l i : ℤ) - i.val + c.val - ((c.val - k.val : ℕ) : ℤ) := by
      have : ((c.val - k.val : ℕ) : ℤ) = (c.val : ℤ) - k.val := Nat.cast_sub hk.2
      linarith
    rw [hcast]
    ring

private theorem jt_mul_toeplitzE_vacuum {R : Type*} [CommRing R] {h e : ℤ → R}
    (he : DualHE h e) {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) (N : ℕ)
    (i c : Fin N) (hi : rank l ≤ i.val) :
    (jtMatrix h l N * toeplitzE e N) i c =
      if c.val = i.val - row l i then 1 else 0 := by
  rw [jt_mul_toeplitzE_entry]
  have hri : row l i ≤ i.val := rank_le_row_le hp hi
  set v : ℕ := i.val - row l i
  by_cases hcv : c.val < v
  · simp only [show c.val ≠ v by omega, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro t _
    have hneg : (row l i : ℤ) - i.val + c.val - t < 0 := by omega
    rw [he.h_neg _ hneg]
    ring
  · have hcv : v ≤ c.val := Nat.le_of_not_lt hcv
    set m : ℕ := c.val - v
    have hsub : ∑ t ∈ Finset.range (c.val + 1),
        (-1 : R) ^ t * h ((row l i : ℤ) - i.val + c.val - t) * e t =
        ∑ t ∈ Finset.range (m + 1), (-1 : R) ^ t * h ((m : ℤ) - t) * e t := by
      rw [show c.val + 1 = (m + 1) + v by omega, Finset.sum_range_add]
      have hzero : ∑ x ∈ Finset.range v,
          (-1 : R) ^ (m + 1 + x) * h ((row l i : ℤ) - i.val + c.val - (m + 1 + x : ℕ)) *
            e (m + 1 + x : ℕ) = 0 := by
        apply Finset.sum_eq_zero
        intro x _
        have hneg : (row l i : ℤ) - i.val + c.val - (m + 1 + x : ℕ) < 0 := by omega
        rw [he.h_neg _ hneg]
        ring
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro t _
      have heq : (row l i : ℤ) - i.val + c.val - t = (m : ℤ) - t := by omega
      rw [heq]
    rw [hsub, he.inv m]
    have hm0 : m = 0 ↔ c.val = v := by omega
    simp [hm0]

private theorem jt_mul_toeplitzE_active {R : Type*} [CommRing R] {h e : ℤ → R}
    (he : DualHE h e) {l : List ℕ} (N : ℕ)
    (i c : Fin N) (hi : i.val < rank l) :
    (jtMatrix h l N * toeplitzE e N) i c =
      (-1 : R) ^ c.val * hookElem h e (row l i - (i.val + 1)) c.val := by
  rw [jt_mul_toeplitzE_entry]
  have hri : i.val < row l i := lt_rank_lt_row hi
  set a : ℕ := row l i - (i.val + 1)
  have hinv := he.inv (a + 1 + c.val)
  simp only [show a + 1 + c.val ≠ 0 by omega, ↓reduceIte] at hinv
  rw [show a + 1 + c.val + 1 = (c.val + 1) + (a + 1) by omega, Finset.sum_range_add] at hinv
  have hfirst : ∑ t ∈ Finset.range (c.val + 1),
      (-1 : R) ^ t * h ((row l i : ℤ) - i.val + c.val - t) * e t =
      ∑ t ∈ Finset.range (c.val + 1),
        (-1 : R) ^ t * h (((a + 1 + c.val : ℕ) : ℤ) - t) * e t := by
    apply Finset.sum_congr rfl
    intro t _
    have : (row l i : ℤ) - i.val + c.val - t = ((a + 1 + c.val : ℕ) : ℤ) - t := by omega
    rw [this]
  rw [hfirst]
  have hneg_sum : ∑ t ∈ Finset.range (c.val + 1),
      (-1 : R) ^ t * h (((a + 1 + c.val : ℕ) : ℤ) - t) * e t =
      - ∑ u ∈ Finset.range (a + 1),
        (-1 : R) ^ (c.val + 1 + u) * h (((a + 1 + c.val : ℕ) : ℤ) - (c.val + 1 + u : ℕ)) *
          e (c.val + 1 + u : ℕ) :=
    eq_neg_of_add_eq_zero_left hinv
  rw [hneg_sum, hookElem, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have harg1 : ((a + 1 + c.val : ℕ) : ℤ) - ((c.val + 1 + u : ℕ) : ℤ) = (a : ℤ) - u := by omega
  have harg2 : ((c.val + 1 + u : ℕ) : ℤ) = (c.val : ℤ) + 1 + u := by omega
  rw [harg1, harg2, pow_add, pow_add, pow_one]
  ring

/-- Classical Giambelli = Row-Indexed Jacobi–Trudi identity in any commutative ring `R`
equipped with sequences `h, e : ℤ → R` satisfying `H(t) E(-t) = 1`.
Holds for every weakly decreasing list `l` and every matrix size `N ≥ column l 0`
(in particular `N = l.length` or any larger padded size). -/
theorem giambelli_eq_jacobiTrudi_ring {R : Type*} [CommRing R] {h e : ℤ → R}
    (he : DualHE h e) (l : List ℕ) (hp : l.Pairwise (· ≥ ·)) (N : ℕ) (hN : column l 0 ≤ N) :
    (giambelliMatrix h e l).det = (jtMatrix h l N).det := by
  have hd : rank l ≤ N := le_trans (diag_le_col_zero hp) hN
  set P : Matrix (Fin N) (Fin N) R := jtMatrix h l N * toeplitzE e N
  set τ : Equiv.Perm (Fin N) := mayaPerm l N hp hN
  set Q : Matrix (Fin N) (Fin N) R := P.submatrix id τ
  have hP_det : P.det = (jtMatrix h l N).det := by
    rw [Matrix.det_mul, toeplitzE_det he N, mul_one]
  have hQ_det : Q.det = ((Equiv.Perm.sign τ : ℤ) : R) * P.det := by
    simpa [Q] using Matrix.det_permute' τ P
  -- Reindex `Q` into `Fin (rank l) ⊕ Fin (N - rank l)` to isolate the `rank l × rank l` block.
  let eqv : Fin (rank l) ⊕ Fin (N - rank l) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))
  let A : Matrix (Fin (rank l)) (Fin (rank l)) R :=
    Matrix.of fun i j => (-1 : R) ^ (legs (rank l) l j) * giambelliMatrix h e l i j
  let B : Matrix (Fin (rank l)) (Fin (N - rank l)) R :=
    Matrix.of fun i j => Q (eqv (Sum.inl i)) (eqv (Sum.inr j))
  have hblock : Matrix.reindex eqv.symm eqv.symm Q = Matrix.fromBlocks A B 0 1 := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, A, Matrix.of_apply, Q, Matrix.submatrix_apply, id_eq]
      have hi : (eqv (Sum.inl i)).val = i.val := by simp [eqv, finSumFinEquiv_apply_left]
      have hj : (eqv (Sum.inl j)).val = j.val := by simp [eqv, finSumFinEquiv_apply_left]
      have hact := jt_mul_toeplitzE_active he (l := l) N (eqv (Sum.inl i)) (τ (eqv (Sum.inl j))) (by omega)
      change (jtMatrix h l N * toeplitzE e N) (eqv (Sum.inl i)) (τ (eqv (Sum.inl j))) = _
      rw [hact]
      have hτj : (τ (eqv (Sum.inl j))).val = legs (rank l) l j := by
        rw [mayaPerm_apply_lt l N hp hN _ (by omega), hj]
        rfl
      rw [hτj, hi]
      rfl
    · simp [Matrix.fromBlocks_apply₁₂, B]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Q, Matrix.submatrix_apply, id_eq]
      have hi : (eqv (Sum.inr i)).val = rank l + i.val := by simp [eqv, finSumFinEquiv_apply_right]
      have hj : (eqv (Sum.inl j)).val = j.val := by simp [eqv, finSumFinEquiv_apply_left]
      change (jtMatrix h l N * toeplitzE e N) (eqv (Sum.inr i)) (τ (eqv (Sum.inl j))) = 0
      rw [jt_mul_toeplitzE_vacuum he hp N (eqv (Sum.inr i)) (τ (eqv (Sum.inl j))) (by omega)]
      suffices hne : (τ (eqv (Sum.inl j))).val ≠ (eqv (Sum.inr i)).val - row l (eqv (Sum.inr i)).val by
        simp [hne]
      intro hEq
      have hEq' : τ (eqv (Sum.inl j)) = τ (eqv (Sum.inr i)) := by
        ext
        rw [mayaPerm_apply_ge l N hp hN (eqv (Sum.inr i)) (by omega)]
        exact hEq
      have hinj := τ.injective hEq'
      have := congrArg Fin.val hinj
      omega
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Q, Matrix.submatrix_apply, id_eq]
      have hi : (eqv (Sum.inr i)).val = rank l + i.val := by simp [eqv, finSumFinEquiv_apply_right]
      have hj : (eqv (Sum.inr j)).val = rank l + j.val := by simp [eqv, finSumFinEquiv_apply_right]
      change (jtMatrix h l N * toeplitzE e N) (eqv (Sum.inr i)) (τ (eqv (Sum.inr j))) = if i = j then 1 else 0
      rw [jt_mul_toeplitzE_vacuum he hp N (eqv (Sum.inr i)) (τ (eqv (Sum.inr j))) (by omega)]
      have hiff : (τ (eqv (Sum.inr j))).val = (eqv (Sum.inr i)).val - row l (eqv (Sum.inr i)).val ↔
          i = j := by
        constructor
        · intro hEq
          have hEq' : τ (eqv (Sum.inr j)) = τ (eqv (Sum.inr i)) := by
            ext
            rw [mayaPerm_apply_ge l N hp hN (eqv (Sum.inr i)) (by omega)]
            exact hEq
          have := eqv.injective (τ.injective hEq')
          exact (Sum.inr.inj this).symm
        · rintro rfl
          exact mayaPerm_apply_ge l N hp hN _ (by omega)
      simp [hiff]
  have hQ_eq_A : Q.det = A.det := by
    rw [← Matrix.det_reindex_self eqv.symm Q, hblock, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, mul_one]
  have hA_det : A.det = (-1 : R) ^ (∑ j : Fin (rank l), legs (rank l) l j) *
      (giambelliMatrix h e l).det := by
    have hmul := Matrix.det_mul_row (fun j : Fin (rank l) => (-1 : R) ^ (legs (rank l) l j))
      (giambelliMatrix h e l)
    rw [Finset.prod_pow_eq_pow_sum] at hmul
    exact hmul
  have hsign : ((Equiv.Perm.sign τ : ℤ) : R) =
      (-1 : R) ^ (∑ j : Fin (rank l), legs (rank l) l j) := by
    rw [sign_mayaPerm l N hp hN]
    push_cast
    rfl
  rw [hQ_eq_A, hA_det, hsign, hP_det] at hQ_det
  set s := ∑ j : Fin (rank l), legs (rank l) l j
  have hcancel : (-1 : R) ^ s * ((-1 : R) ^ s * (giambelliMatrix h e l).det) =
      (-1 : R) ^ s * ((-1 : R) ^ s * (jtMatrix h l N).det) :=
    congrArg ((-1 : R) ^ s * ·) hQ_det
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, one_mul] at hcancel
  exact hcancel

end Bonsai.JacobiTrudi

namespace Bonsai.JacobiTrudi

open Bonsai

/-! ## Section 3: Symmetric Function Ring `Λ_ℚ = ℚ[p_1, p_2, ...]`, Newton Recurrences, and Hall Pairing -/

/-- Elementary symmetric polynomial `e_n` in power sums via Newton's recurrence
`n e_n = ∑_{k=1}^n (-1)^{k-1} p_k e_{n-k}`. -/
def eNat : ℕ → SymPoly
  | 0 => 1
  | m + 1 =>
    (((m + 1 : ℕ) : ℚ)⁻¹) •
      ∑ k : Fin (m + 1), ((-1 : ℚ) ^ k.val • MvPolynomial.X (k.val + 1)) * eNat (m - k.val)

/-- Integer-indexed complete homogeneous symmetric polynomial `h_z` (`0` for `z < 0`). -/
def hSym : ℤ → SymPoly
  | Int.ofNat n => hNat n
  | Int.negSucc _ => 0

/-- Integer-indexed elementary symmetric polynomial `e_z` (`0` for `z < 0`). -/
def eSym : ℤ → SymPoly
  | Int.ofNat n => eNat n
  | Int.negSucc _ => 0

theorem hSym_ofNat (n : ℕ) : hSym n = hNat n := rfl
theorem eSym_ofNat (n : ℕ) : eSym n = eNat n := rfl

theorem hSym_neg {z : ℤ} (hz : z < 0) : hSym z = 0 := by
  cases z with
  | ofNat n => exact absurd hz (not_lt_of_ge (Int.natCast_nonneg n))
  | negSucc n => rfl

theorem eSym_neg {z : ℤ} (hz : z < 0) : eSym z = 0 := by
  cases z with
  | ofNat n => exact absurd hz (not_lt_of_ge (Int.natCast_nonneg n))
  | negSucc n => rfl

theorem hNat_newton (n : ℕ) :
    (n : ℚ) • hNat n = ∑ j ∈ Finset.range n, MvPolynomial.X (j + 1) * hNat (n - 1 - j) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [hNat, smul_smul, mul_inv_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0), one_smul]
    rw [Fin.sum_univ_eq_sum_range (fun j => MvPolynomial.X (j + 1) * hNat (m - j))]
    rfl

theorem eNat_newton (n : ℕ) :
    (n : ℚ) • eNat n =
      ∑ j ∈ Finset.range n, ((-1 : ℚ) ^ j • MvPolynomial.X (j + 1)) * eNat (n - 1 - j) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [eNat, smul_smul, mul_inv_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0), one_smul]
    rw [Fin.sum_univ_eq_sum_range (fun j => ((-1 : ℚ) ^ j • MvPolynomial.X (j + 1)) * eNat (m - j))]
    rfl

private theorem neg_one_pow_smul (k : ℕ) (p : SymPoly) :
    (-1 : ℚ) ^ k • p = (-1 : SymPoly) ^ k * p := by
  rw [Algebra.smul_def]
  congr 1
  simp

theorem hSym_eSym_inv (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : SymPoly) ^ k * hSym ((n : ℤ) - k) * eSym k =
      if n = 0 then 1 else 0 := by
  have hcast : ∀ k ∈ Finset.range (n + 1),
      hSym ((n : ℤ) - k) = hNat (n - k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have : ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) := by omega
    rw [this]; rfl
  have hrew : ∑ k ∈ Finset.range (n + 1), (-1 : SymPoly) ^ k * hSym ((n : ℤ) - k) * eSym k =
      ∑ k ∈ Finset.range (n + 1), (-1 : SymPoly) ^ k * hNat (n - k) * eNat k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hcast k hk, eSym_ofNat]
  rw [hrew]
  cases n with
  | zero => simp [hNat, eNat]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    suffices hmul : ((m + 1 : ℕ) : ℚ) •
        (∑ k ∈ Finset.range (m + 2), (-1 : SymPoly) ^ k * hNat (m + 1 - k) * eNat k) = 0 by
      have := congrArg ((((m + 1 : ℕ) : ℚ)⁻¹) • ·) hmul
      rw [smul_smul, inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0), one_smul,
        smul_zero] at this
      exact this
    rw [Finset.smul_sum]
    have hsplit : ∑ k ∈ Finset.range (m + 2),
        ((m + 1 : ℕ) : ℚ) • ((-1 : SymPoly) ^ k * hNat (m + 1 - k) * eNat k) =
        (∑ k ∈ Finset.range (m + 2),
          (-1 : SymPoly) ^ k * (((m + 1 - k : ℕ) : ℚ) • hNat (m + 1 - k)) * eNat k) +
        (∑ k ∈ Finset.range (m + 2),
          (-1 : SymPoly) ^ k * hNat (m + 1 - k) * ((k : ℚ) • eNat k)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      have hq : ((m + 1 : ℕ) : ℚ) = ((m + 1 - k : ℕ) : ℚ) + (k : ℚ) := by
        exact_mod_cast (show m + 1 = (m + 1 - k) + k by omega)
      rw [hq, add_smul]
      simp only [smul_mul_assoc, mul_smul_comm]
    rw [hsplit]
    let T := Finset.sigma (Finset.range (m + 1)) (fun j => Finset.range (m + 1 - j))
    let f : (Σ _ : ℕ, ℕ) → SymPoly :=
      fun p => (-1 : SymPoly) ^ p.2 * (MvPolynomial.X (p.1 + 1) * hNat (m - p.1 - p.2)) * eNat p.2
    have hA : ∑ k ∈ Finset.range (m + 2),
        (-1 : SymPoly) ^ k * (((m + 1 - k : ℕ) : ℚ) • hNat (m + 1 - k)) * eNat k =
        ∑ p ∈ T, f p := by
      have h1 : ∑ k ∈ Finset.range (m + 2),
          (-1 : SymPoly) ^ k * (((m + 1 - k : ℕ) : ℚ) • hNat (m + 1 - k)) * eNat k =
          ∑ p ∈ Finset.sigma (Finset.range (m + 2)) (fun k => Finset.range (m + 1 - k)),
            (-1 : SymPoly) ^ p.1 * (MvPolynomial.X (p.2 + 1) * hNat (m + 1 - p.1 - 1 - p.2)) * eNat p.1 := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro k _
        rw [hNat_newton (m + 1 - k), Finset.mul_sum, Finset.sum_mul]
      rw [h1]
      refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, T] at hp ⊢
        omega
      · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        cases heq.1; cases heq.2; rfl
      · intro ⟨j, k⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, T] at hp
        refine ⟨⟨k, j⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · intro ⟨k, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        dsimp only [f]
        rw [show m + 1 - k - 1 - j = m - j - k by omega]
    have hB : ∑ k ∈ Finset.range (m + 2),
        (-1 : SymPoly) ^ k * hNat (m + 1 - k) * ((k : ℚ) • eNat k) =
        - ∑ p ∈ T, f p := by
      have h1 : ∑ k ∈ Finset.range (m + 2),
          (-1 : SymPoly) ^ k * hNat (m + 1 - k) * ((k : ℚ) • eNat k) =
          ∑ p ∈ Finset.sigma (Finset.range (m + 2)) (fun k => Finset.range k),
            (-1 : SymPoly) ^ p.1 * hNat (m + 1 - p.1) *
              (((-1 : ℚ) ^ p.2 • MvPolynomial.X (p.2 + 1)) * eNat (p.1 - 1 - p.2)) := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro k _
        rw [eNat_newton k, Finset.mul_sum]
      rw [h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun p => ⟨p.2, p.1 - 1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, T] at hp ⊢
        omega
      · intro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hr⟩ := heq
        have hk : k₁ = k₂ := by omega
        subst hk; rfl
      · intro ⟨j, r⟩ hp
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, T] at hp
        refine ⟨⟨j + 1 + r, j⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
          omega
        · dsimp only
          congr 1
          omega
      · intro ⟨k, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        dsimp only [f]
        rw [neg_one_pow_smul]
        have hpow : (-1 : SymPoly) ^ k = (-1 : SymPoly) ^ (k - 1 - j) * (-1 : SymPoly) ^ j * (-1) := by
          have hk' : (-1 : SymPoly) ^ k = (-1 : SymPoly) ^ ((k - 1 - j) + j + 1) := by
            congr 1; omega
          rw [hk', pow_add, pow_add, pow_one]
        have hm : m + 1 - k = m - j - (k - 1 - j) := by omega
        have hsq : (-1 : SymPoly) ^ j * (-1 : SymPoly) ^ j = 1 := by
          rw [← mul_pow]; norm_num
        rw [hpow, hm]
        calc
          (-1 : SymPoly) ^ (k - 1 - j) * (-1 : SymPoly) ^ j * -1 * hNat (m - j - (k - 1 - j)) *
              ((-1 : SymPoly) ^ j * MvPolynomial.X (j + 1) * eNat (k - 1 - j))
            = - ((-1 : SymPoly) ^ j * (-1 : SymPoly) ^ j) *
                ((-1 : SymPoly) ^ (k - 1 - j) * (MvPolynomial.X (j + 1) * hNat (m - j - (k - 1 - j))) *
                  eNat (k - 1 - j)) := by ring
          _ = - ((-1 : SymPoly) ^ (k - 1 - j) * (MvPolynomial.X (j + 1) * hNat (m - j - (k - 1 - j))) *
                eNat (k - 1 - j)) := by rw [hsq]; ring
    rw [hA, hB, add_neg_cancel]

theorem dualHE_sym : DualHE hSym eSym where
  h_neg := fun _ hz => hSym_neg hz
  h_zero := by simp [hSym, hNat]
  e_neg := fun _ hz => eSym_neg hz
  e_zero := by simp [eSym, eNat]
  inv := hSym_eSym_inv

/-- Classical row-indexed Jacobi–Trudi polynomial in `Λ_ℚ = ℚ[p_1, p_2, ...]`. -/
def jacobiTrudiPoly (l : List ℕ) (N : ℕ) : SymPoly := (jtMatrix hSym l N).det

/-- Frobenius–Giambelli hook-determinant polynomial in `Λ_ℚ = ℚ[p_1, p_2, ...]`. -/
def giambelliPoly (l : List ℕ) : SymPoly := (giambelliMatrix hSym eSym l).det

/-- Exact polynomial identity in `Λ_ℚ`: Giambelli = Row-Indexed Jacobi–Trudi. -/
theorem giambelliPoly_eq_jacobiTrudiPoly (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) :
    giambelliPoly l = jacobiTrudiPoly l N :=
  giambelli_eq_jacobiTrudi_ring dualHE_sym l hp N hN

/-! ### Partial Derivatives and the Hall Derivation `D_k = k ∂/∂p_k` via Dual Numbers -/

/-- Dual numbers `R[ε]/(ε²)` used to construct partial derivatives cleanly as ring homs. -/
@[ext]
structure Dual (R : Type*) where
  fst : R
  snd : R

instance {R : Type*} [Zero R] : Zero (Dual R) := ⟨⟨0, 0⟩⟩
instance {R : Type*} [Zero R] [One R] : One (Dual R) := ⟨⟨1, 0⟩⟩
instance {R : Type*} [Add R] : Add (Dual R) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
instance {R : Type*} [Neg R] : Neg (Dual R) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
instance {R : Type*} [Sub R] : Sub (Dual R) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
instance {R : Type*} [Add R] [Mul R] : Mul (Dual R) :=
  ⟨fun a b => ⟨a.fst * b.fst, a.fst * b.snd + a.snd * b.fst⟩⟩

@[simp] theorem Dual.zero_fst {R : Type*} [Zero R] : (0 : Dual R).fst = 0 := rfl
@[simp] theorem Dual.zero_snd {R : Type*} [Zero R] : (0 : Dual R).snd = 0 := rfl
@[simp] theorem Dual.one_fst {R : Type*} [Zero R] [One R] : (1 : Dual R).fst = 1 := rfl
@[simp] theorem Dual.one_snd {R : Type*} [Zero R] [One R] : (1 : Dual R).snd = 0 := rfl
@[simp] theorem Dual.add_fst {R : Type*} [Add R] (a b : Dual R) : (a + b).fst = a.fst + b.fst := rfl
@[simp] theorem Dual.add_snd {R : Type*} [Add R] (a b : Dual R) : (a + b).snd = a.snd + b.snd := rfl
@[simp] theorem Dual.neg_fst {R : Type*} [Neg R] (a : Dual R) : (-a).fst = -a.fst := rfl
@[simp] theorem Dual.neg_snd {R : Type*} [Neg R] (a : Dual R) : (-a).snd = -a.snd := rfl
@[simp] theorem Dual.sub_fst {R : Type*} [Sub R] (a b : Dual R) : (a - b).fst = a.fst - b.fst := rfl
@[simp] theorem Dual.sub_snd {R : Type*} [Sub R] (a b : Dual R) : (a - b).snd = a.snd - b.snd := rfl
@[simp] theorem Dual.mul_fst {R : Type*} [Add R] [Mul R] (a b : Dual R) :
    (a * b).fst = a.fst * b.fst := rfl
@[simp] theorem Dual.mul_snd {R : Type*} [Add R] [Mul R] (a b : Dual R) :
    (a * b).snd = a.fst * b.snd + a.snd * b.fst := rfl

instance {R : Type*} [CommRing R] : CommRing (Dual R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

/-- Dual-number evaluation ring homomorphism extracting `p ↦ (p, ∂p/∂X_k)`. -/
def dualEval (k : ℕ) : SymPoly →+* Dual SymPoly :=
  MvPolynomial.eval₂Hom
    { toFun := fun a => ⟨MvPolynomial.C a, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun a b => by ext <;> simp }
    (fun j => ⟨MvPolynomial.X j, if j = k then 1 else 0⟩)

theorem dualEval_fst (k : ℕ) (p : SymPoly) : (dualEval k p).fst = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [dualEval]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, Dual.mul_fst, hp]; simp [dualEval]

/-- Partial derivative `∂/∂p_k` on `SymPoly = MvPolynomial ℕ ℚ`. -/
def pderiv (k : ℕ) (p : SymPoly) : SymPoly := (dualEval k p).snd

theorem pderiv_C (k : ℕ) (a : ℚ) : pderiv k (MvPolynomial.C a) = 0 := by
  simp [pderiv, dualEval]

theorem pderiv_X (k j : ℕ) : pderiv k (MvPolynomial.X j) = if j = k then 1 else 0 := by
  simp [pderiv, dualEval]

theorem pderiv_zero (k : ℕ) : pderiv k 0 = 0 := by
  simpa using pderiv_C k 0

theorem pderiv_one (k : ℕ) : pderiv k 1 = 0 := by
  simpa using pderiv_C k 1

theorem pderiv_add (k : ℕ) (p q : SymPoly) : pderiv k (p + q) = pderiv k p + pderiv k q := by
  simp [pderiv, map_add]

theorem pderiv_mul (k : ℕ) (p q : SymPoly) :
    pderiv k (p * q) = p * pderiv k q + pderiv k p * q := by
  change (dualEval k (p * q)).snd = _
  rw [map_mul]
  change (dualEval k p).fst * (dualEval k q).snd + (dualEval k p).snd * (dualEval k q).fst = _
  rw [dualEval_fst, dualEval_fst]
  rfl

theorem pderiv_smul (k : ℕ) (c : ℚ) (p : SymPoly) : pderiv k (c • p) = c • pderiv k p := by
  rw [Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, pderiv_mul, pderiv_C,
    zero_mul, add_zero]

/-- The Hall derivation `D_k = k ∂/∂p_k`, adjoint to multiplication by `p_k`. -/
def hallDeriv (k : ℕ) (p : SymPoly) : SymPoly := (k : ℚ) • pderiv k p

theorem hallDeriv_C (k : ℕ) (a : ℚ) : hallDeriv k (MvPolynomial.C a) = 0 := by
  simp [hallDeriv, pderiv_C]

theorem hallDeriv_zero (k : ℕ) : hallDeriv k 0 = 0 := by
  simp [hallDeriv, pderiv_zero]

theorem hallDeriv_one (k : ℕ) : hallDeriv k 1 = 0 := by
  simp [hallDeriv, pderiv_one]

theorem hallDeriv_X (k j : ℕ) :
    hallDeriv k (MvPolynomial.X j) = if j = k then MvPolynomial.C (k : ℚ) else 0 := by
  rw [hallDeriv, pderiv_X]
  split_ifs
  · rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
  · simp

theorem hallDeriv_add (k : ℕ) (p q : SymPoly) :
    hallDeriv k (p + q) = hallDeriv k p + hallDeriv k q := by
  simp [hallDeriv, pderiv_add, smul_add]

theorem hallDeriv_smul (k : ℕ) (c : ℚ) (p : SymPoly) :
    hallDeriv k (c • p) = c • hallDeriv k p := by
  rw [hallDeriv, pderiv_smul, hallDeriv, smul_comm]

theorem hallDeriv_mul (k : ℕ) (p q : SymPoly) :
    hallDeriv k (p * q) = p * hallDeriv k q + hallDeriv k p * q := by
  rw [hallDeriv, pderiv_mul, smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← hallDeriv, ← hallDeriv]

theorem hallDeriv_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → SymPoly) :
    hallDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, hallDeriv k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hallDeriv_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, hallDeriv_add, ih]

theorem hallDeriv_prod {ι : Type*} [DecidableEq ι] (k : ℕ) (s : Finset ι) (f : ι → SymPoly) :
    hallDeriv k (∏ i ∈ s, f i) =
      ∑ i ∈ s, hallDeriv k (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp [hallDeriv_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hallDeriv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    rw [add_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

theorem hallDeriv_hNat {k : ℕ} (hk : 0 < k) (n : ℕ) :
    hallDeriv k (hNat n) = hSym ((n : ℤ) - k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [hNat, hallDeriv_one, hSym_neg (by omega)]
    | succ m =>
      suffices hmul : ((m + 1 : ℕ) : ℚ) • hallDeriv k (hNat (m + 1)) =
          ((m + 1 : ℕ) : ℚ) • hSym (((m + 1 : ℕ) : ℤ) - k) by
        have := congrArg ((((m + 1 : ℕ) : ℚ)⁻¹) • ·) hmul
        rw [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0),
          one_smul, one_smul] at this
        exact this
      rw [← hallDeriv_smul, hNat_newton (m + 1), hallDeriv_sum]
      simp_rw [hallDeriv_mul, Finset.sum_add_distrib]
      by_cases hkm : m + 1 < k
      · have hs1 : ∑ j ∈ Finset.range (m + 1),
            MvPolynomial.X (j + 1) * hallDeriv k (hNat (m + 1 - 1 - j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [ih (m + 1 - 1 - j) (by omega), hSym_neg (by omega), mul_zero]
        have hs2 : ∑ j ∈ Finset.range (m + 1),
            hallDeriv k (MvPolynomial.X (j + 1)) * hNat (m + 1 - 1 - j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hallDeriv_X]
          simp [show j + 1 ≠ k by omega]
        rw [hs1, hs2, add_zero, hSym_neg (by omega), smul_zero]
      · have hkm' : k ≤ m + 1 := Nat.le_of_not_lt hkm
        set r : ℕ := m + 1 - k
        have harg : (((m + 1 : ℕ) : ℤ) - k) = (r : ℤ) := by omega
        rw [harg, hSym_ofNat]
        have hs2 : ∑ j ∈ Finset.range (m + 1),
            hallDeriv k (MvPolynomial.X (j + 1)) * hNat (m + 1 - 1 - j) =
            (k : ℚ) • hNat r := by
          rw [Finset.sum_eq_single_of_mem (k - 1) (Finset.mem_range.mpr (by omega))]
          · rw [hallDeriv_X, show k - 1 + 1 = k by omega, show m + 1 - 1 - (k - 1) = r by omega]
            simp only [↓reduceIte, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
          · intro j _ hne
            rw [hallDeriv_X]
            simp [show j + 1 ≠ k by omega]
        have hs1 : ∑ j ∈ Finset.range (m + 1),
            MvPolynomial.X (j + 1) * hallDeriv k (hNat (m + 1 - 1 - j)) =
            (r : ℚ) • hNat r := by
          rw [show m + 1 = r + k by omega, Finset.sum_range_add]
          have htail : ∑ x ∈ Finset.range k,
              MvPolynomial.X (r + x + 1) * hallDeriv k (hNat (r + k - 1 - (r + x))) = 0 := by
            apply Finset.sum_eq_zero
            intro x _
            rw [ih (r + k - 1 - (r + x)) (by omega), hSym_neg (by omega), mul_zero]
          rw [htail, add_zero, hNat_newton r]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [ih (r + k - 1 - j) (by omega)]
          have heq : ((r + k - 1 - j : ℕ) : ℤ) - k = ((r - 1 - j : ℕ) : ℤ) := by omega
          rw [heq, hSym_ofNat]
        rw [hs1, hs2, ← add_smul]
        congr 1
        exact_mod_cast (show r + k = m + 1 by omega)

theorem hallDeriv_hSym {k : ℕ} (hk : 0 < k) (z : ℤ) :
    hallDeriv k (hSym z) = hSym (z - k) := by
  cases z with
  | ofNat n => exact hallDeriv_hNat hk n
  | negSucc n =>
    rw [hSym, hallDeriv_zero, hSym_neg (by omega)]

theorem hallDeriv_eNat {k : ℕ} (hk : 0 < k) (n : ℕ) :
    hallDeriv k (eNat n) = (-1 : ℚ) ^ (k - 1) • eSym ((n : ℤ) - k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [eNat, hallDeriv_one, eSym_neg (by omega), smul_zero]
    | succ m =>
      suffices hmul : ((m + 1 : ℕ) : ℚ) • hallDeriv k (eNat (m + 1)) =
          ((m + 1 : ℕ) : ℚ) • ((-1 : ℚ) ^ (k - 1) • eSym (((m + 1 : ℕ) : ℤ) - k)) by
        have := congrArg ((((m + 1 : ℕ) : ℚ)⁻¹) • ·) hmul
        rw [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0),
          one_smul, one_smul] at this
        exact this
      rw [← hallDeriv_smul, eNat_newton (m + 1), hallDeriv_sum]
      simp_rw [hallDeriv_mul, Finset.sum_add_distrib]
      by_cases hkm : m + 1 < k
      · have hs1 : ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℚ) ^ j • MvPolynomial.X (j + 1)) * hallDeriv k (eNat (m + 1 - 1 - j)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [ih (m + 1 - 1 - j) (by omega), eSym_neg (by omega), smul_zero, mul_zero]
        have hs2 : ∑ j ∈ Finset.range (m + 1),
            hallDeriv k ((-1 : ℚ) ^ j • MvPolynomial.X (j + 1)) * eNat (m + 1 - 1 - j) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hallDeriv_smul, hallDeriv_X]
          simp [show j + 1 ≠ k by omega]
        rw [hs1, hs2, add_zero, eSym_neg (by omega), smul_zero, smul_zero]
      · have hkm' : k ≤ m + 1 := Nat.le_of_not_lt hkm
        set r : ℕ := m + 1 - k
        have harg : (((m + 1 : ℕ) : ℤ) - k) = (r : ℤ) := by omega
        rw [harg, eSym_ofNat]
        have hs2 : ∑ j ∈ Finset.range (m + 1),
            hallDeriv k ((-1 : ℚ) ^ j • MvPolynomial.X (j + 1)) * eNat (m + 1 - 1 - j) =
            (k : ℚ) • ((-1 : ℚ) ^ (k - 1) • eNat r) := by
          rw [Finset.sum_eq_single_of_mem (k - 1) (Finset.mem_range.mpr (by omega))]
          · rw [hallDeriv_smul, hallDeriv_X, show k - 1 + 1 = k by omega,
              show m + 1 - 1 - (k - 1) = r by omega]
            simp only [↓reduceIte, smul_mul_assoc, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
            rw [smul_comm]
          · intro j _ hne
            rw [hallDeriv_smul, hallDeriv_X]
            simp [show j + 1 ≠ k by omega]
        have hs1 : ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℚ) ^ j • MvPolynomial.X (j + 1)) * hallDeriv k (eNat (m + 1 - 1 - j)) =
            (r : ℚ) • ((-1 : ℚ) ^ (k - 1) • eNat r) := by
          rw [show m + 1 = r + k by omega, Finset.sum_range_add]
          have htail : ∑ x ∈ Finset.range k,
              ((-1 : ℚ) ^ (r + x) • MvPolynomial.X (r + x + 1)) *
                hallDeriv k (eNat (r + k - 1 - (r + x))) = 0 := by
            apply Finset.sum_eq_zero
            intro x _
            rw [ih (r + k - 1 - (r + x)) (by omega), eSym_neg (by omega), smul_zero, mul_zero]
          rw [htail, add_zero, smul_comm, eNat_newton r, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [ih (r + k - 1 - j) (by omega)]
          have heq : ((r + k - 1 - j : ℕ) : ℤ) - k = ((r - 1 - j : ℕ) : ℤ) := by omega
          rw [heq, eSym_ofNat, mul_smul_comm]
        rw [hs1, hs2, ← add_smul]
        congr 1
        exact_mod_cast (show r + k = m + 1 by omega)

theorem hallDeriv_eSym {k : ℕ} (hk : 0 < k) (z : ℤ) :
    hallDeriv k (eSym z) = (-1 : ℚ) ^ (k - 1) • eSym (z - k) := by
  cases z with
  | ofNat n => exact hallDeriv_eNat hk n
  | negSucc n =>
    rw [eSym, hallDeriv_zero, eSym_neg (by omega), smul_zero]

/-! ### Hall Pairing and Symmetric Bilinear Hall Inner Product on `Λ_ℚ` -/

/-- Hall pairing `⟨p_μ, f⟩ = (∏_{k ∈ μ} k ∂/∂p_k) f |_{p=0}`. -/
def hallPair : List ℕ → SymPoly → ℚ
  | [], f => MvPolynomial.constantCoeff f
  | k :: μ, f => hallPair μ (hallDeriv k f)

theorem hallPair_zero (μ : List ℕ) : hallPair μ 0 = 0 := by
  induction μ with
  | nil => simp [hallPair]
  | cons k μ ih => rw [hallPair, hallDeriv_zero, ih]

theorem hallPair_add (μ : List ℕ) (f g : SymPoly) :
    hallPair μ (f + g) = hallPair μ f + hallPair μ g := by
  induction μ generalizing f g with
  | nil => simp [hallPair]
  | cons k μ ih => rw [hallPair, hallDeriv_add, ih]; rfl

theorem hallPair_smul (μ : List ℕ) (c : ℚ) (f : SymPoly) :
    hallPair μ (c • f) = c * hallPair μ f := by
  induction μ generalizing f with
  | nil => simp [hallPair, Algebra.smul_def]
  | cons k μ ih => rw [hallPair, hallDeriv_smul, ih]; rfl

theorem hallPair_sum {ι : Type*} (μ : List ℕ) (s : Finset ι) (f : ι → SymPoly) :
    hallPair μ (∑ i ∈ s, f i) = ∑ i ∈ s, hallPair μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hallPair_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, hallPair_add, ih]

/-- Power-sum monomial `p_μ = ∏_{k ∈ μ} p_k` in `Λ_ℚ`. -/
def pWord (μ : List ℕ) : SymPoly := (μ.map MvPolynomial.X).prod

/-- Multiplicity exponent `ℕ →₀ ℕ` of a cycle-type word `μ`. -/
def wordExp : List ℕ → (ℕ →₀ ℕ)
  | [] => 0
  | k :: μ => wordExp μ + Finsupp.single k 1

theorem pWord_eq_monomial (μ : List ℕ) :
    pWord μ = MvPolynomial.monomial (wordExp μ) 1 := by
  induction μ with
  | nil => simp [pWord, wordExp]
  | cons k μ ih =>
    rw [pWord, List.map_cons, List.prod_cons, ← pWord, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one, wordExp, add_comm]

/-- Classical centralizer weight `z_m = ∏_k k^{m_k} · m_k!`. -/
def zWeight (m : ℕ →₀ ℕ) : ℚ :=
  ∏ k ∈ m.support, (k : ℚ) ^ (m k) * ((m k).factorial : ℚ)

theorem zWeight_zero : zWeight 0 = 1 := by
  simp [zWeight]

theorem zWeight_add_single (m : ℕ →₀ ℕ) (k : ℕ) :
    zWeight (m + Finsupp.single k 1) = (k : ℚ) * ((m k + 1 : ℕ) : ℚ) * zWeight m := by
  classical
  unfold zWeight
  have hsupp : (m + Finsupp.single k 1).support = insert k m.support := by
    ext j
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [hsupp]
  by_cases hkm : k ∈ m.support
  · rw [Finset.insert_eq_of_mem hkm]
    rw [← Finset.mul_prod_erase _ _ hkm, ← Finset.mul_prod_erase _ _ hkm]
    have hrest : ∏ j ∈ m.support.erase k,
        (j : ℚ) ^ ((m + Finsupp.single k 1 : ℕ →₀ ℕ) j) *
          (((m + Finsupp.single k 1 : ℕ →₀ ℕ) j).factorial : ℚ) =
        ∏ j ∈ m.support.erase k, (j : ℚ) ^ (m j) * ((m j).factorial : ℚ) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [hne.symm]
    rw [hrest]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    ring
  · have hmk0 : m k = 0 := Finsupp.notMem_support_iff.mp hkm
    rw [Finset.prod_insert hkm]
    have hrest : ∏ j ∈ m.support,
        (j : ℚ) ^ ((m + Finsupp.single k 1 : ℕ →₀ ℕ) j) *
          (((m + Finsupp.single k 1 : ℕ →₀ ℕ) j).factorial : ℚ) =
        ∏ j ∈ m.support, (j : ℚ) ^ (m j) * ((m j).factorial : ℚ) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ k := fun h => hkm (h ▸ hj)
      simp [hne.symm]
    rw [hrest]
    simp [hmk0]

/-- Classical symmetric bilinear Hall inner product on `Λ_ℚ = ℚ[p_1, p_2, ...]`:
`⟨f, g⟩_Hall = ∑_m [p^m]f · [p^m]g · z_m`. -/
def hallInner (f g : SymPoly) : ℚ :=
  ∑ m ∈ f.support, f.coeff m * g.coeff m * zWeight m

theorem hallInner_symm (f g : SymPoly) : hallInner f g = hallInner g f := by
  classical
  unfold hallInner
  have h1 : ∑ m ∈ f.support, f.coeff m * g.coeff m * zWeight m =
      ∑ m ∈ f.support ∩ g.support, f.coeff m * g.coeff m * zWeight m := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro m hm hnot
    have hg0 : g.coeff m = 0 := by
      rw [← MvPolynomial.notMem_support_iff]
      intro hg; exact hnot (Finset.mem_inter.mpr ⟨hm, hg⟩)
    simp [hg0]
  have h2 : ∑ m ∈ g.support, g.coeff m * f.coeff m * zWeight m =
      ∑ m ∈ f.support ∩ g.support, g.coeff m * f.coeff m * zWeight m := by
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro m hm hnot
    have hf0 : f.coeff m = 0 := by
      rw [← MvPolynomial.notMem_support_iff]
      intro hf; exact hnot (Finset.mem_inter.mpr ⟨hf, hm⟩)
    simp [hf0]
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem hallInner_monomial_left (m : ℕ →₀ ℕ) (c : ℚ) (g : SymPoly) :
    hallInner (MvPolynomial.monomial m c) g = c * g.coeff m * zWeight m := by
  classical
  unfold hallInner
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial m c).support = {m} := by
      ext n
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]
    rw [hsupp, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem hallInner_pWord (μ : List ℕ) (g : SymPoly) :
    hallInner (pWord μ) g = g.coeff (wordExp μ) * zWeight (wordExp μ) := by
  rw [pWord_eq_monomial, hallInner_monomial_left, one_mul]

/-- The Hall inner product satisfies the textbook orthogonality relation
`⟨p_μ, p_ν⟩_Hall = z_μ δ_{μ ~ ν}`. -/
theorem hallInner_pWord_pWord (μ ν : List ℕ) :
    hallInner (pWord μ) (pWord ν) =
      if wordExp μ = wordExp ν then zWeight (wordExp μ) else 0 := by
  rw [hallInner_pWord, pWord_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases h : wordExp μ = wordExp ν <;> simp [h, eq_comm]

theorem hallInner_add_left (f₁ f₂ g : SymPoly) :
    hallInner (f₁ + f₂) g = hallInner f₁ g + hallInner f₂ g := by
  classical
  unfold hallInner
  have hsub (h : SymPoly) (hs : h.support ⊆ f₁.support ∪ f₂.support) :
      ∑ m ∈ h.support, h.coeff m * g.coeff m * zWeight m =
      ∑ m ∈ f₁.support ∪ f₂.support, h.coeff m * g.coeff m * zWeight m := by
    apply Finset.sum_subset hs
    intro m _ hnot
    have : h.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
    rw [this, zero_mul, zero_mul]
  rw [hsub (f₁ + f₂) MvPolynomial.support_add, hsub f₁ Finset.subset_union_left,
    hsub f₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  ring

theorem hallInner_smul_left (c : ℚ) (f g : SymPoly) :
    hallInner (c • f) g = c * hallInner f g := by
  classical
  unfold hallInner
  have hsub : ∑ m ∈ (c • f).support, (c • f).coeff m * g.coeff m * zWeight m =
      ∑ m ∈ f.support, (c • f).coeff m * g.coeff m * zWeight m := by
    apply Finset.sum_subset MvPolynomial.support_smul
    intro m _ hnot
    have : (c • f).coeff m = 0 := MvPolynomial.notMem_support_iff.mp hnot
    rw [this, zero_mul, zero_mul]
  rw [hsub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  ring

theorem hallInner_zero_left (g : SymPoly) : hallInner 0 g = 0 := by
  simp [hallInner]

theorem hallInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → SymPoly) (g : SymPoly) :
    hallInner (∑ i ∈ s, f i) g = ∑ i ∈ s, hallInner (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hallInner_zero_left]
  | @insert a s ha ih => simp [Finset.sum_insert ha, hallInner_add_left, ih]

private theorem hallDeriv_X_pow (k j n : ℕ) :
    hallDeriv k ((MvPolynomial.X j : SymPoly) ^ n) =
      if j = k then
        if n = 0 then 0 else ((k : ℚ) * (n : ℚ)) • (MvPolynomial.X j : SymPoly) ^ (n - 1)
      else 0 := by
  induction n with
  | zero => simp [hallDeriv_one]
  | succ n ih =>
    rw [pow_succ, hallDeriv_mul, ih, hallDeriv_X]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      cases n with
      | zero =>
        simp only [↓reduceIte, pow_zero, one_mul, zero_mul, add_zero]
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        simp
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, smul_mul_assoc, ← pow_succ]
        rw [mul_comm ((MvPolynomial.X j : SymPoly) ^ (n + 1)), ← MvPolynomial.algebraMap_eq,
          ← Algebra.smul_def, ← add_smul]
        congr 1
        push_cast
        ring
    · simp [hjk]

private theorem hallDeriv_monomial (k : ℕ) (m : ℕ →₀ ℕ) (c : ℚ) :
    hallDeriv k (MvPolynomial.monomial m c) =
      if m k = 0 then 0
      else MvPolynomial.monomial (m - Finsupp.single k 1) ((k : ℚ) * (m k : ℚ) * c) := by
  classical
  have hprod : MvPolynomial.monomial m c =
      MvPolynomial.C c * ∏ j ∈ m.support, (MvPolynomial.X j : SymPoly) ^ (m j) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hprod, hallDeriv_mul, hallDeriv_C, zero_mul, add_zero, hallDeriv_prod]
  by_cases hmk : m k = 0
  · simp only [hmk, ↓reduceIte]
    have hk_not : k ∉ m.support := Finsupp.notMem_support_iff.mpr hmk
    have hsum0 : ∑ i ∈ m.support,
        hallDeriv k ((MvPolynomial.X i : SymPoly) ^ (m i)) *
          ∏ j ∈ m.support.erase i, (MvPolynomial.X j : SymPoly) ^ (m j) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ k := fun h => hk_not (h ▸ hi)
      rw [hallDeriv_X_pow]
      simp [hne]
    rw [hsum0, mul_zero]
  · simp only [hmk, ↓reduceIte]
    have hk_mem : k ∈ m.support := Finsupp.mem_support_iff.mpr hmk
    rw [Finset.sum_eq_single_of_mem k hk_mem]
    · rw [hallDeriv_X_pow]
      simp only [↓reduceIte, hmk]
      have hmon : MvPolynomial.monomial (m - Finsupp.single k 1) ((k : ℚ) * (m k : ℚ) * c) =
          MvPolynomial.C ((k : ℚ) * (m k : ℚ) * c) *
            ∏ j ∈ (m - Finsupp.single k 1).support,
              (MvPolynomial.X j : SymPoly) ^ ((m - Finsupp.single k 1 : ℕ →₀ ℕ) j) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod]
      have hsub : (m - Finsupp.single k 1).support ⊆ m.support := by
        intro j hj
        simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply] at hj ⊢
        by_cases hjk : k = j <;> simp_all
      have hprod_eq : ∏ j ∈ (m - Finsupp.single k 1).support,
          (MvPolynomial.X j : SymPoly) ^ ((m - Finsupp.single k 1 : ℕ →₀ ℕ) j) =
          (MvPolynomial.X k : SymPoly) ^ (m k - 1) *
            ∏ j ∈ m.support.erase k, (MvPolynomial.X j : SymPoly) ^ (m j) := by
        calc
          ∏ j ∈ (m - Finsupp.single k 1).support,
              (MvPolynomial.X j : SymPoly) ^ ((m - Finsupp.single k 1 : ℕ →₀ ℕ) j)
            = ∏ j ∈ m.support, (MvPolynomial.X j : SymPoly) ^ ((m - Finsupp.single k 1 : ℕ →₀ ℕ) j) := by
                apply Finset.prod_subset hsub
                intro j _ hnot
                have h0 : (m - Finsupp.single k 1 : ℕ →₀ ℕ) j = 0 := Finsupp.notMem_support_iff.mp hnot
                simp [h0]
          _ = (MvPolynomial.X k : SymPoly) ^ ((m - Finsupp.single k 1 : ℕ →₀ ℕ) k) *
                ∏ j ∈ m.support.erase k,
                  (MvPolynomial.X j : SymPoly) ^ ((m - Finsupp.single k 1 : ℕ →₀ ℕ) j) := by
                rw [← Finset.mul_prod_erase m.support _ hk_mem]
          _ = (MvPolynomial.X k : SymPoly) ^ (m k - 1) *
                ∏ j ∈ m.support.erase k, (MvPolynomial.X j : SymPoly) ^ (m j) := by
                congr 1
                · simp
                · apply Finset.prod_congr rfl
                  intro j hj
                  have hne : j ≠ k := (Finset.mem_erase.mp hj).1
                  simp [hne.symm]
      rw [hmon, hprod_eq, map_mul, smul_mul_assoc, ← mul_smul_comm, Algebra.smul_def,
        MvPolynomial.algebraMap_eq]
      ring
    · intro i _ hne
      rw [hallDeriv_X_pow]
      simp [hne]

/-- The Hall derivation pairing `hallPair μ f` equals the symmetric bilinear Hall inner product
`⟨p_μ, f⟩_Hall`. -/
theorem hallPair_eq_hallInner (μ : List ℕ) (f : SymPoly) :
    hallPair μ f = hallInner (pWord μ) f := by
  induction μ generalizing f with
  | nil =>
    rw [hallPair, hallInner_pWord, wordExp, zWeight_zero, mul_one,
      MvPolynomial.constantCoeff_eq]
  | cons k μ ih =>
    rw [hallPair, ih, hallInner_pWord, hallInner_pWord, wordExp]
    have hcoeff : (hallDeriv k f).coeff (wordExp μ) =
        (k : ℚ) * ((wordExp μ k + 1 : ℕ) : ℚ) * f.coeff (wordExp μ + Finsupp.single k 1) := by
      have hf : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) :=
        f.as_sum
      conv_lhs => rw [hf]
      rw [hallDeriv_sum, MvPolynomial.coeff_sum]
      by_cases hmem : wordExp μ + Finsupp.single k 1 ∈ f.support
      · rw [Finset.sum_eq_single_of_mem (wordExp μ + Finsupp.single k 1) hmem]
        · rw [hallDeriv_monomial]
          have hne : (wordExp μ + Finsupp.single k 1 : ℕ →₀ ℕ) k ≠ 0 := by simp
          simp only [hne, ↓reduceIte]
          have hsub : wordExp μ + Finsupp.single k 1 - Finsupp.single k 1 = wordExp μ := by
            ext j; simp
          rw [hsub, MvPolynomial.coeff_monomial]
          simp [mul_assoc]
        · intro m _ hne
          rw [hallDeriv_monomial]
          split_ifs with hm0
          · simp
          · rw [MvPolynomial.coeff_monomial]
            suffices hne' : m - Finsupp.single k 1 ≠ wordExp μ by simp [hne']
            intro heq
            apply hne
            ext j
            have hj := congrArg (fun u : ℕ →₀ ℕ => u j) heq
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hj ⊢
            by_cases hjk : j = k
            · subst hjk
              simp only [↓reduceIte] at hj ⊢
              omega
            · simp only [Ne.symm hjk, ↓reduceIte, tsub_zero, add_zero] at hj ⊢
              exact hj
      · have hf0 : f.coeff (wordExp μ + Finsupp.single k 1) = 0 :=
          MvPolynomial.notMem_support_iff.mp hmem
        rw [hf0, mul_zero]
        apply Finset.sum_eq_zero
        intro m _
        rw [hallDeriv_monomial]
        split_ifs with hm0
        · simp
        · rw [MvPolynomial.coeff_monomial]
          suffices hne' : m - Finsupp.single k 1 ≠ wordExp μ by simp [hne']
          intro heq
          apply hmem
          have hm_eq : m = wordExp μ + Finsupp.single k 1 := by
            ext j
            have hj := congrArg (fun u : ℕ →₀ ℕ => u j) heq
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hj ⊢
            by_cases hjk : j = k
            · subst hjk
              simp only [↓reduceIte] at hj ⊢
              omega
            · simp only [Ne.symm hjk, ↓reduceIte, tsub_zero, add_zero] at hj ⊢
              exact hj
          rwa [← hm_eq]
    rw [hcoeff, zWeight_add_single]
    ring

/-! ## Section 4: Character and Schur Bridges (`Bonsai.character` and `Bonsai.schur`) -/

theorem constantCoeff_hNat (n : ℕ) :
    MvPolynomial.constantCoeff (hNat n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [hNat]
  | succ m =>
    simp only [hNat, Nat.succ_ne_zero, ↓reduceIte, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, MvPolynomial.constantCoeff_C, map_sum, MvPolynomial.constantCoeff_X, zero_mul,
      Finset.sum_const_zero, mul_zero]

theorem constantCoeff_eNat (n : ℕ) :
    MvPolynomial.constantCoeff (eNat n) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [eNat]
  | succ m =>
    simp only [eNat, Nat.succ_ne_zero, ↓reduceIte, Algebra.smul_def, MvPolynomial.algebraMap_eq,
      map_mul, MvPolynomial.constantCoeff_C, map_sum, MvPolynomial.constantCoeff_X, mul_zero,
      zero_mul, Finset.sum_const_zero]

theorem constantCoeff_hSym (z : ℤ) :
    MvPolynomial.constantCoeff (hSym z) = if z = 0 then 1 else 0 := by
  cases z with
  | ofNat n =>
    rw [hSym, constantCoeff_hNat]
    simp
  | negSucc n =>
    simp [hSym]

theorem constantCoeff_eSym (z : ℤ) :
    MvPolynomial.constantCoeff (eSym z) = if z = 0 then 1 else 0 := by
  cases z with
  | ofNat n =>
    rw [eSym, constantCoeff_eNat]
    simp
  | negSucc n =>
    simp [eSym]

/-- Shifted Frobenius hook entry in `Λ_ℚ` tracking accumulated degrees `(x, y)`. -/
def hookShift (a b x y : ℕ) : SymPoly :=
  ∑ u ∈ Finset.range (a + 1),
    (-1 : ℚ) ^ u • (hSym ((a : ℤ) - u - x) * eSym ((b : ℤ) + 1 + u - y))

/-- Shifted Giambelli determinant in `Λ_ℚ` tracking slot degrees `s : Degrees d`. -/
def giambelliShift {d : ℕ} (a b : Fin d → ℕ) (s : Degrees d) : SymPoly :=
  (Matrix.of fun i j => hookShift (a i) (b j) (s.1 i) (s.2 j)).det

theorem hookShift_zero (a b : ℕ) : hookShift a b 0 0 = hookElem hSym eSym a b := by
  unfold hookShift hookElem
  apply Finset.sum_congr rfl
  intro u _
  rw [neg_one_pow_smul]
  simp only [Nat.cast_zero, sub_zero, mul_assoc]

theorem giambelliShift_zero (l : List ℕ) :
    giambelliShift (arms (rank l) l) (legs (rank l) l) (0, 0) = giambelliPoly l := by
  unfold giambelliShift giambelliPoly giambelliMatrix
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  exact hookShift_zero (arms (rank l) l i) (legs (rank l) l j)

theorem constantCoeff_hookShift (a b x y : ℕ) :
    MvPolynomial.constantCoeff (hookShift a b x y) = hook a b x y := by
  unfold hookShift hook
  rw [map_sum]
  by_cases hxa : x ≤ a
  · rw [Finset.sum_eq_single_of_mem (a - x) (Finset.mem_range.mpr (by omega))]
    · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.constantCoeff_C,
        constantCoeff_hSym, constantCoeff_eSym]
      have h1 : (a : ℤ) - ((a - x : ℕ) : ℤ) - x = 0 := by omega
      rw [h1]
      by_cases hy : y = b + 1 + (a - x)
      · simp [hxa, hy]
      · simp [hxa, hy]; omega
    · intro u hu hne
      rw [Finset.mem_range] at hu
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.constantCoeff_C,
        constantCoeff_hSym]
      have h1 : (a : ℤ) - (u : ℤ) - x ≠ 0 := by omega
      simp [h1]
  · simp only [hxa, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_range] at hu
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.constantCoeff_C,
      constantCoeff_hSym]
    have h1 : (a : ℤ) - (u : ℤ) - x ≠ 0 := by omega
    simp [h1]

theorem constantCoeff_giambelliShift {d : ℕ} (a b : Fin d → ℕ) (s : Degrees d) :
    MvPolynomial.constantCoeff (giambelliShift a b s) = minor a b s := by
  unfold giambelliShift minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact constantCoeff_hookShift (a i) (b j) (s.1 i) (s.2 j)

theorem hallDeriv_hookShift {k : ℕ} (hk : 0 < k) (a b x y : ℕ) :
    hallDeriv k (hookShift a b x y) =
      hookShift a b (x + k) y + (-1 : ℚ) ^ (k - 1) • hookShift a b x (y + k) := by
  unfold hookShift
  rw [hallDeriv_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [hallDeriv_smul, hallDeriv_mul, hallDeriv_hSym hk, hallDeriv_eSym hk]
  have h1 : (a : ℤ) - u - x - k = (a : ℤ) - u - ((x + k : ℕ) : ℤ) := by push_cast; ring
  have h2 : (b : ℤ) + 1 + u - y - k = (b : ℤ) + 1 + u - ((y + k : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, mul_smul_comm, smul_add, smul_comm ((-1 : ℚ) ^ u) ((-1 : ℚ) ^ (k - 1)), add_comm]

private theorem hallDeriv_intCast_mul (k : ℕ) (z : ℤ) (p : SymPoly) :
    hallDeriv k ((z : SymPoly) * p) = (z : SymPoly) * hallDeriv k p := by
  have hz : (z : SymPoly) = MvPolynomial.C (z : ℚ) :=
    (map_intCast (MvPolynomial.C : ℚ →+* SymPoly) z).symm
  rw [hz, hallDeriv_mul, hallDeriv_C, zero_mul, add_zero]

theorem hallDeriv_giambelliShift {d : ℕ} (a b : Fin d → ℕ) {k : ℕ} (hk : 0 < k) (s : Degrees d) :
    hallDeriv k (giambelliShift a b s) =
      ∑ i : Fin d, (giambelliShift a b (raise s.1 i k, s.2) +
        (-1 : ℚ) ^ (k - 1) • giambelliShift a b (s.1, raise s.2 i k)) := by
  unfold giambelliShift
  rw [Matrix.det_apply', hallDeriv_sum]
  have hstep : ∀ σ : Equiv.Perm (Fin d),
      hallDeriv k (((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin d, hookShift (a (σ j)) (b j) (s.1 (σ j)) (s.2 j)) =
      (∑ r : Fin d, ((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin d, hookShift (a (σ j)) (b j) (raise s.1 r k (σ j)) (s.2 j)) +
      (∑ c : Fin d, (-1 : ℚ) ^ (k - 1) • (((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin d, hookShift (a (σ j)) (b j) (s.1 (σ j)) (raise s.2 c k j))) := by
    intro σ
    rw [hallDeriv_intCast_mul, hallDeriv_prod]
    simp_rw [hallDeriv_hookShift hk, add_mul]
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [← Equiv.sum_comp σ.symm]
      apply Finset.sum_congr rfl
      intro r _
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm r))]
      congr 1
      · simp [raise]
      · apply Finset.prod_congr rfl
        intro j hj
        have hne : σ j ≠ r := by
          intro hEq
          have := (Finset.mem_erase.mp hj).1
          apply this
          rw [← hEq, Equiv.symm_apply_apply]
        simp [raise, hne]
    · apply Finset.sum_congr rfl
      intro c _
      rw [smul_mul_assoc, mul_smul_comm]
      congr 2
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
      congr 1
      · simp [raise]
      · apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ c := (Finset.mem_erase.mp hj).1
        simp [raise, hne]
  have hrew : ∑ σ : Equiv.Perm (Fin d),
      hallDeriv k (((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin d, (Matrix.of fun i j => hookShift (a i) (b j) (s.1 i) (s.2 j)) (σ j) j) =
      (∑ σ : Equiv.Perm (Fin d), ∑ r : Fin d, ((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin d, hookShift (a (σ j)) (b j) (raise s.1 r k (σ j)) (s.2 j)) +
      (∑ σ : Equiv.Perm (Fin d), ∑ c : Fin d, (-1 : ℚ) ^ (k - 1) • (((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin d, hookShift (a (σ j)) (b j) (s.1 (σ j)) (raise s.2 c k j))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    exact hstep σ
  rw [hrew, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.det_apply']
    rfl
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Matrix.det_apply', Finset.smul_sum]
    rfl

theorem hallPair_giambelliShift {d : ℕ} (a b : Fin d → ℕ) (μ : List ℕ)
    (hμ : ∀ k ∈ μ, 0 < k) (s : Degrees d) :
    hallPair μ (giambelliShift a b s) =
      distribute μ (fun t => minor a b (fun i => s.1 i + t.1 i, fun j => s.2 j + t.2 j)) := by
  induction μ generalizing s with
  | nil =>
    rw [hallPair, constantCoeff_giambelliShift, distribute]
    have h0 : ((fun i => s.1 i + (0 : Fin d → ℕ) i), (fun j => s.2 j + (0 : Fin d → ℕ) j)) = s := by
      cases s; simp
    rw [h0]
  | cons k μ ih =>
    rw [List.forall_mem_cons] at hμ
    rw [hallPair, hallDeriv_giambelliShift a b hμ.1 s, hallPair_sum]
    rw [distribute, Moves.dist_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hallPair_add, hallPair_smul, Moves.dist_add, Moves.dist_mul, ih hμ.2, ih hμ.2]
    congr 1
    · congr 1
      funext t
      have h1 : (fun j => raise s.1 i k j + t.1 j) = (fun j => s.1 j + raise t.1 i k j) := by
        funext j; simp only [raise]; split_ifs <;> omega
      rw [h1]
    · congr 2
      funext t
      have h2 : (fun j => raise s.2 i k j + t.2 j) = (fun j => s.2 j + raise t.2 i k j) := by
        funext j; simp only [raise]; split_ifs <;> omega
      rw [h2]

/-- The Hall pairing of `p_μ` against the Giambelli polynomial `giambelliPoly l` equals
`Bonsai.character l μ` for every positive cycle-type word `μ`. -/
theorem hallPair_giambelliPoly (l μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    hallPair μ (giambelliPoly l) = character l μ := by
  rw [← giambelliShift_zero l, hallPair_giambelliShift _ _ μ hμ (0, 0)]
  unfold character
  congr 1
  funext t
  have ht : ((fun i => (0 : Fin (rank l) → ℕ) i + t.1 i),
      (fun j => (0 : Fin (rank l) → ℕ) j + t.2 j)) = t := by
    cases t; simp
  rw [ht]
  rfl

/-- **Main Character Jacobi–Trudi Bridge (Hall derivation form)**:
For any weakly decreasing `l : List ℕ`, any `N ≥ column l 0` (in particular `N = l.length`),
and any positive cycle-type word `μ`, `Bonsai.character l μ` equals the Hall pairing of `p_μ`
against the classical `N × N` row-indexed Jacobi–Trudi determinant `det_{i,j} (h_{λ_i - i + j})`. -/
theorem character_eq_hallPair_jacobiTrudi (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    character l μ = hallPair μ (jacobiTrudiPoly l N) := by
  rw [← hallPair_giambelliPoly l μ hμ, giambelliPoly_eq_jacobiTrudiPoly l hp N hN]

/-- **Main Character Jacobi–Trudi Bridge (Hall inner product form)**:
`Bonsai.character l μ = ⟨p_μ, det_{i,j}(h_{λ_i - i + j})⟩_Hall`. -/
theorem character_eq_hallInner_jacobiTrudi (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    character l μ = hallInner (pWord μ) (jacobiTrudiPoly l N) := by
  rw [character_eq_hallPair_jacobiTrudi l hp N hN μ hμ, hallPair_eq_hallInner]

/-- Canonical `l.length × l.length` specialization for any `PartitionOf n l`. -/
theorem character_eq_jacobiTrudi {n : ℕ} {l : List ℕ} (p : PartitionOf n l)
    (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    character l μ = hallInner (pWord μ) (jacobiTrudiPoly l l.length) :=
  character_eq_hallInner_jacobiTrudi l p.2.1 l.length (col_le_length l 0) μ hμ

/-! ### Direct Slot-Distribution Form of the Row-Indexed Jacobi–Trudi Character -/

/-- Distribute each cycle length `k ∈ μ` into one of `r` complete-homogeneous slots. -/
def distributeH {r : ℕ} : List ℕ → ((Fin r → ℕ) → ℚ) → ℚ
  | [], f => f 0
  | k :: μ, f => distributeH μ fun s => ∑ i : Fin r, f (raise s i k)

theorem distributeH_add {r : ℕ} (μ : List ℕ) (f g : (Fin r → ℕ) → ℚ) :
    distributeH μ (fun s => f s + g s) = distributeH μ f + distributeH μ g := by
  induction μ generalizing f g with
  | nil => rfl
  | cons k μ ih =>
    rw [distributeH, distributeH, distributeH, ← ih]
    congr 1; funext s
    rw [← Finset.sum_add_distrib]

theorem distributeH_zero {r : ℕ} (μ : List ℕ) : distributeH (r := r) μ (fun _ => 0) = 0 := by
  induction μ with
  | nil => rfl
  | cons k μ ih =>
    rw [distributeH]
    simpa using ih

theorem distributeH_sum {r : ℕ} {ι : Type*} (μ : List ℕ) (S : Finset ι)
    (f : ι → (Fin r → ℕ) → ℚ) :
    distributeH μ (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, distributeH μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [distributeH_zero]
  | @insert a S ha ih => simp [Finset.sum_insert ha, distributeH_add, ih]

/-- Row-indexed Jacobi–Trudi degree-matching minor at slot-degree vector `s : Fin N → ℕ`. -/
def jtMinor (l : List ℕ) (N : ℕ) (s : Fin N → ℕ) : ℚ :=
  (Matrix.of fun i j : Fin N =>
    if (s i : ℤ) = (row l i : ℤ) - i.val + j.val then 1 else 0).det

/-- Shifted row-indexed Jacobi–Trudi determinant in `Λ_ℚ`. -/
def jtShift (l : List ℕ) (N : ℕ) (s : Fin N → ℕ) : SymPoly :=
  (Matrix.of fun i j : Fin N => hSym ((row l i : ℤ) - i.val + j.val - s i)).det

theorem jtShift_zero (l : List ℕ) (N : ℕ) : jtShift l N 0 = jacobiTrudiPoly l N := by
  unfold jtShift jacobiTrudiPoly jtMatrix
  congr 1; ext i j; simp

theorem constantCoeff_jtShift (l : List ℕ) (N : ℕ) (s : Fin N → ℕ) :
    MvPolynomial.constantCoeff (jtShift l N s) = jtMinor l N s := by
  unfold jtShift jtMinor
  rw [RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, constantCoeff_hSym]
  have hiff : ((row l i : ℤ) - i.val + j.val - s i = 0) ↔
      ((s i : ℤ) = (row l i : ℤ) - i.val + j.val) := by omega
  simp [hiff]

theorem hallDeriv_jtShift (l : List ℕ) (N : ℕ) {k : ℕ} (hk : 0 < k) (s : Fin N → ℕ) :
    hallDeriv k (jtShift l N s) = ∑ r : Fin N, jtShift l N (raise s r k) := by
  unfold jtShift
  rw [Matrix.det_apply', hallDeriv_sum]
  have hstep : ∀ σ : Equiv.Perm (Fin N),
      hallDeriv k (((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin N, hSym ((row l (σ j) : ℤ) - (σ j).val + j.val - s (σ j))) =
      ∑ r : Fin N, ((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin N, hSym ((row l (σ j) : ℤ) - (σ j).val + j.val - raise s r k (σ j)) := by
    intro σ
    rw [hallDeriv_intCast_mul, hallDeriv_prod, Finset.mul_sum, ← Equiv.sum_comp σ.symm]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm r))]
    congr 1
    · rw [hallDeriv_hSym hk]
      simp only [Equiv.apply_symm_apply, raise, ↓reduceIte]
      congr 1; push_cast; ring
    · apply Finset.prod_congr rfl
      intro j hj
      have hne : σ j ≠ r := by
        intro hEq
        apply (Finset.mem_erase.mp hj).1
        rw [← hEq, Equiv.symm_apply_apply]
      simp [raise, hne]
  have hrew : ∑ σ : Equiv.Perm (Fin N),
      hallDeriv k (((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin N, (Matrix.of fun i j : Fin N => hSym ((row l i : ℤ) - i.val + j.val - s i)) (σ j) j) =
      ∑ σ : Equiv.Perm (Fin N), ∑ r : Fin N, ((Equiv.Perm.sign σ : ℤ) : SymPoly) *
        ∏ j : Fin N, hSym ((row l (σ j) : ℤ) - (σ j).val + j.val - raise s r k (σ j)) := by
    apply Finset.sum_congr rfl
    intro σ _
    exact hstep σ
  rw [hrew, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.det_apply']
  rfl

theorem hallPair_jtShift (l : List ℕ) (N : ℕ) (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k)
    (s : Fin N → ℕ) :
    hallPair μ (jtShift l N s) =
      distributeH μ (fun t => jtMinor l N (fun i => s i + t i)) := by
  induction μ generalizing s with
  | nil =>
    rw [hallPair, constantCoeff_jtShift, distributeH]
    simp
  | cons k μ ih =>
    rw [List.forall_mem_cons] at hμ
    rw [hallPair, hallDeriv_jtShift l N hμ.1 s, hallPair_sum, distributeH, distributeH_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [ih hμ.2]
    congr 1; funext t
    have h1 : (fun i => raise s r k i + t i) = (fun i => s i + raise t r k i) := by
      funext i; simp only [raise]; split_ifs <;> omega
    rw [h1]

theorem hallPair_jacobiTrudiPoly (l : List ℕ) (N : ℕ) (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    hallPair μ (jacobiTrudiPoly l N) = distributeH μ (jtMinor l N) := by
  rw [← jtShift_zero l N, hallPair_jtShift l N μ hμ 0]
  congr 1; funext t; congr 1; funext i; simp

/-- **Direct Slot-Distribution Character Bridge**:
`Bonsai.character l μ` equals distributing the cycle lengths of `μ` into the `N` complete
slots of the row-indexed Jacobi–Trudi minor `jtMinor l N`. -/
theorem character_eq_distributeH_jacobiTrudi (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    character l μ = distributeH μ (jtMinor l N) := by
  rw [character_eq_hallPair_jacobiTrudi l hp N hN μ hμ, hallPair_jacobiTrudiPoly l N μ hμ]

/-! ### Forest-Level Bridges: `recordSym F` and `Bonsai.schur F l` -/

/-- The commutative record symmetric function of a rooted forest `F` in `Λ_ℚ = ℚ[p_1, p_2, ...]`:
`R_sym(F) = (1 / |F|!) ∑_{μ ∈ words F} p_μ`. -/
def recordSym {h : ℕ} (F : Forest h) : SymPoly :=
  (((size F).factorial : ℚ)⁻¹) • ((words (size F) F).map pWord).sum

theorem eval_pWord (p : ℕ → ℚ) (μ : List ℕ) :
    MvPolynomial.eval p (pWord μ) = (μ.map p).prod := by
  induction μ with
  | nil => simp [pWord]
  | cons k μ ih =>
    rw [pWord, List.map_cons, List.prod_cons, map_mul, MvPolynomial.eval_X, ← pWord, ih,
      List.map_cons, List.prod_cons]

/-- Evaluating `recordSym F` at any power-sum specialization `p : ℕ → ℚ` recovers
`Bonsai.powerSum F p`. -/
theorem recordSym_eval {h : ℕ} (F : Forest h) (p : ℕ → ℚ) :
    MvPolynomial.eval p (recordSym F) = powerSum F p := by
  unfold recordSym powerSum R
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
    map_multiset_sum, Multiset.map_map]
  have hmap : Multiset.map ((MvPolynomial.eval p) ∘ pWord) (words (size F) F) =
      Multiset.map (fun μ => (μ.map p).prod) (words (size F) F) := by
    apply Multiset.map_congr rfl
    intro μ _
    exact eval_pWord p μ
  rw [hmap, scale_words, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : ((size F).factorial : ℚ) ≠ 0), one_mul]

private theorem hallInner_multiset_sum_left (M : Multiset SymPoly) (g : SymPoly) :
    hallInner M.sum g = (M.map fun f => hallInner f g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [hallInner_zero_left]
  | cons a M ih => simp [hallInner_add_left, ih]

/-- Pairing `recordSym F` against any symmetric polynomial `g ∈ Λ_ℚ` via the Hall inner product
equals the record-law expectation `R F (fun μ => ⟨p_μ, g⟩_Hall)`. -/
theorem hallInner_recordSym {h : ℕ} (F : Forest h) (g : SymPoly) :
    hallInner (recordSym F) g = R F (fun μ => hallInner (pWord μ) g) := by
  unfold recordSym R
  rw [hallInner_smul_left, hallInner_multiset_sum_left, Multiset.map_map]
  have hsc := scale_words (size F) F (fun μ => hallInner (pWord μ) g)
  change (((size F).factorial : ℚ)⁻¹) *
      ((words (size F) F).map (fun μ => hallInner (pWord μ) g)).sum = _
  rw [hsc, ← mul_assoc, inv_mul_cancel₀ (by positivity : ((size F).factorial : ℚ) ≠ 0), one_mul]

/-- **Main Schur Jacobi–Trudi Bridge (Record expectation form)**:
`Bonsai.schur F l = R F (fun μ => hallPair μ (jacobiTrudiPoly l N))`. -/
theorem schur_eq_R_jacobiTrudi {h : ℕ} (F : Forest h) (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) :
    schur F l = R F (fun μ => hallPair μ (jacobiTrudiPoly l N)) := by
  unfold schur
  exact Moves.R_congr F (fun μ hμ => character_eq_hallPair_jacobiTrudi l hp N hN μ hμ)

/-- **Main Schur Jacobi–Trudi Bridge (Hall inner product form)**:
`Bonsai.schur F l = ⟨recordSym F, det_{i,j}(h_{λ_i - i + j})⟩_Hall`. -/
theorem schur_eq_hallInner_jacobiTrudi {h : ℕ} (F : Forest h) (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) :
    schur F l = hallInner (recordSym F) (jacobiTrudiPoly l N) := by
  rw [hallInner_recordSym, schur_eq_R_jacobiTrudi F l hp N hN]
  exact Moves.R_congr F (fun μ _ => hallPair_eq_hallInner μ (jacobiTrudiPoly l N))

/-- **Main Schur Jacobi–Trudi Bridge (Direct slot-distribution form)**:
`Bonsai.schur F l = R F (fun μ => distributeH μ (jtMinor l N))`. -/
theorem schur_eq_R_distributeH_jacobiTrudi {h : ℕ} (F : Forest h) (l : List ℕ)
    (hp : l.Pairwise (· ≥ ·)) (N : ℕ) (hN : column l 0 ≤ N) :
    schur F l = R F (fun μ => distributeH μ (jtMinor l N)) := by
  unfold schur
  exact Moves.R_congr F (fun μ hμ => character_eq_distributeH_jacobiTrudi l hp N hN μ hμ)

/-- Canonical `l.length × l.length` Schur bridge for any `PartitionOf n l`. -/
theorem schur_eq_jacobiTrudi {h n : ℕ} (F : Forest h) {l : List ℕ} (p : PartitionOf n l) :
    schur F l = hallInner (recordSym F) (jacobiTrudiPoly l l.length) :=
  schur_eq_hallInner_jacobiTrudi F l p.2.1 l.length (col_le_length l 0)

end Bonsai.JacobiTrudi
