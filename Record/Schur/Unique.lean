module

public import Record.Schur.Expansion
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! Compute the Hall derivations on the Newton power sums,
prove the row Gram identity, then use invertibility for uniqueness. -/
noncomputable section
namespace Bonsai.JT
open MvPolynomial Finset Matrix
open scoped Classical
variable {n k : ℕ}

theorem d_nat (k m : ℕ) (p : Sym) : delta k (m*p) = m*delta k p := by
  simpa using d_left k (m:ℚ) p

theorem d_power (hk : 0 < k) (n : ℕ) : delta k (power n) = if n = k then (k:Sym) else 0 := by
  let a : ℕ → Sym := fun i => (i:Sym)*H i
  have h (i : ℕ) : delta k (a i) = part a i k + (k:Sym)*part H i k := by
    unfold a
    rw [d_nat,d_H hk]
    by_cases e : k ≤ i
    · simp only [part,ite_eq_left e,Nat.cast_sub e]; ring
    · simp [part,e]
  have e : delta k (power n) = conv (fun i => part a i k) E n +
      (k:Sym)*conv (fun i => part H i k) E n - conv a (fun j => part E j k) n := by
    rw [newton_p]
    change delta k (conv a E n) = _
    simp only [conv,d_sum,d_mul,h,d_E hk,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _; ring
  rw [e,conv_unshift a E,conv_shift H E]
  unfold part
  simp only [inverse]
  by_cases hkn : n = k
  · subst n; simp
  · by_cases lt : k ≤ n
    · simp [lt, show n-k ≠ 0 by omega, hkn]
    · simp [lt,hkn]

theorem eps_power (n : ℕ) : eps (power n) = 0 := by
  rw [newton_p,conv,map_sum]
  apply sum_eq_zero
  intro i hi
  by_cases h : i = 0 <;> simp [h]

theorem d_word (hk : 0 < k) (μ : List ℕ) : delta k (powerWord μ) =
    C ((μ.count k:ℚ)*k) * powerWord (μ.erase k) := by
  induction μ with
  | nil => simp [powerWord]
  | cons a μ ih =>
    have e (i : ℕ) (w : List ℕ) : powerWord (i::w) = power i * powerWord w := by simp [powerWord]
    rw [e,d_mul,d_power hk,ih,List.count_cons]
    by_cases h : a = k
    · subst a
      have aux : C ((μ.count k:ℚ)*k)*powerWord μ =
          power k * (C ((μ.count k:ℚ)*k)*powerWord (μ.erase k)) := by
        by_cases hm : k ∈ μ
        · have he : powerWord μ = power k * powerWord (μ.erase k) :=
            ((List.perm_cons_erase hm).map power).prod_eq.trans (e k _)
          rw [he];ring
        · simp [List.count_eq_zero.mpr hm]
      rw [← aux,List.erase_cons_head]
      simp only [beq_self_eq_true,ite_true,Nat.cast_add,Nat.cast_one,map_mul,map_add,map_one,map_natCast]
      ring
    · rw [List.erase_cons_tail (by simpa using h),e]
      simp [h]; ring

/-- z_μ as the successive choices of a marked occurrence of a part. -/
def centralizer : List ℕ → ℚ
  | [] => 1
  | k::μ => (((k::μ).count k:ℚ)*k)*centralizer μ

theorem centralizer_pos {μ : List ℕ} (hp : ∀ k ∈ μ, 0 < k) : 0 < centralizer μ := by
  induction μ with
  | nil => simp [centralizer]
  | cons k μ ih =>
    have hk := hp k (by simp)
    have hc : 0 < (k::μ).count k := List.count_pos_iff.mpr (by simp)
    have h := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    rw [centralizer]; positivity

theorem hall_powers {μ ν : List ℕ} (hp : ∀ k ∈ μ, 0 < k) :
    hall μ (powerWord ν) = if μ.Perm ν then centralizer μ else 0 := by
  induction μ generalizing ν with
  | nil =>
    cases ν with
    | nil => simp [hall,powerWord,centralizer]
    | cons j ν => simp [hall,powerWord,eps_power]
  | cons k μ ih =>
    have hk := hp k (by simp)
    rw [hall,d_word hk,hall_scalar,ih (fun j hj => hp j (List.mem_cons_of_mem _ hj))]
    by_cases he : (k::μ).Perm ν
    · have hm : k ∈ ν := he.mem_iff.mp (by simp)
      have h := (he.trans (List.perm_cons_erase hm)).cons_inv
      rw [ite_eq_left he,ite_eq_left h,centralizer,he.count_eq k]
    · rw [ite_eq_right he]
      by_cases hm : k ∈ ν
      · have h : ¬μ.Perm (ν.erase k) := fun p => he ((p.cons k).trans (List.perm_cons_erase hm).symm)
        rw [ite_eq_right h,mul_zero]
      · simp [List.count_eq_zero.mpr hm]

abbrev Shape (n : ℕ) := {l // l ∈ diagrams n}

def table (n : ℕ) : Matrix (Shape n) (Shape n) ℚ := Matrix.of fun μ l => character l.1 μ.1

theorem gram (n : ℕ) : table n * (table n)ᵀ = Matrix.diagonal (fun μ : Shape n => centralizer μ.1) := by
  apply Matrix.ext
  intro μ ν
  have p := mem_diagrams.mp μ.2
  have q := mem_diagrams.mp ν.2
  have z := hall_powers (ν := ν.1) p.2.2
  rw [frobenius ν.1 q.2.2,q.1,hall_sum] at z
  have eq : (μ.1.Perm ν.1) ↔ μ = ν := by
    constructor
    · exact fun e => Subtype.ext (e.eq_of_pairwise' p.2.1 q.2.1)
    · rintro rfl; exact .refl _
  simp only [Matrix.mul_apply,table,Matrix.of_apply,Matrix.transpose_apply,Matrix.diagonal_apply]
  rw [← sum_coe_sort] at z
  trans ∑ l : Shape n, hall μ.1 (C (character l.1 ν.1)*schurPoly l.1)
  · apply sum_congr rfl
    intro l _
    rw [hall_scalar,← character_jacobi (mem_diagrams.mp l.2) μ.1 p.2.2,mul_comm]
  · simpa only [eq] using z

theorem table_unit (n : ℕ) : IsUnit (table n) := by
  have e := congrArg Matrix.det (gram n)
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal] at e
  have h : (∏ μ : Shape n, centralizer μ.1) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro μ _
    exact (centralizer_pos (mem_diagrams.mp μ.2).2.2).ne'
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  intro he
  rw [he,zero_mul] at e
  exact h e.symm

theorem coefficients_unique (n : ℕ) (f g : List ℕ → ℚ)
    (e : (∑ l ∈ diagrams n, C (f l)*schurPoly l) = ∑ l ∈ diagrams n, C (g l)*schurPoly l)
    {l : List ℕ} (p : PartitionOf n l) : f l = g l := by
  have evals (μ : Shape n) (b : List ℕ → ℚ) :
      hall μ.1 (∑ r ∈ diagrams n, C (b r)*schurPoly r) =
        (table n *ᵥ (fun r => b r.1)) μ := by
    rw [hall_sum,← sum_coe_sort]
    unfold mulVec dotProduct
    apply sum_congr rfl
    intro r _
    rw [hall_scalar,← character_jacobi (mem_diagrams.mp r.2) μ.1 (mem_diagrams.mp μ.2).2.2,mul_comm]
    rfl
  have eq : table n *ᵥ (fun r => f r.1) = table n *ᵥ (fun r => g r.1) := by
    funext μ
    rw [← evals,← evals,e]
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (table_unit n)
  exact congrFun (inj eq) (⟨l,mem_diagrams.mpr p⟩ : Shape n)

/-- `Bonsai.schur` is the unique coefficient family on the genuine diagrams. -/
theorem record_unique {h : ℕ} (F : Forest h) (f : List ℕ → ℚ)
    (e : record F = ∑ l ∈ diagrams (size F), C (f l) * schurPoly l)
    {l : List ℕ} (p : PartitionOf (size F) l) : schur F l = f l :=
  coefficients_unique _ (schur F) f ((record_expansion F).symm.trans e) p
end Bonsai.JT
