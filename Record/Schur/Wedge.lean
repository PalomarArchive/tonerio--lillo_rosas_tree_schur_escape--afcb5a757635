module

public import Record.Schur.Jacobi
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-! Matrix wedge realization in the free complete ring. A single cycle lowers
a column in an arbitrary minor by Hall differentiation, and raises a row by
ordinary multiplication by the power sum. Both directions are proved. -/
noncomputable section
namespace Bonsai.JT
open Finset Matrix MvPolynomial
variable {N : ℕ}
abbrev State (N : ℕ) := Fin N → ℕ
def base (N : ℕ) : State N := Fin.val

def kernel (v w : State N) : Matrix (Fin N) (Fin N) Sym := Matrix.of fun i j => part H (v i) (w j)
def bracket (v w : State N) := (kernel v w).det
def wedge (v : State N) := bracket v (base N)

theorem d_bracket (v w : State N) {k : ℕ} (hk : 0 < k) :
    delta k (bracket v w) = ∑ j, bracket v (raise w j k) := by
  have e (u : State N) : bracket v u = ∑ σ : Equiv.Perm (Fin N),
      C ((σ.sign.val:ℤ):ℚ) * ∏ i, part H (v (σ i)) (u i) := by
    simp only [bracket,Matrix.det_apply',map_intCast,kernel,Matrix.of_apply]
  simp only [e,d_sum,d_left,d_prod,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro σ _
  rw [← mul_prod_erase univ (fun i => part H (v (σ i)) (raise w j k i)) (mem_univ j),
    (d_part hk _ _).1]
  have r : raise w j k j = w j + k := by simp [raise]
  rw [r]
  congr 2
  apply prod_congr rfl
  intro i hi
  simp [raise,(mem_erase.mp hi).1]

theorem bracket_repeat (v w : State N) (h : ¬Function.Injective w) : bracket v w = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,ne⟩ := h
  exact det_zero_of_column_eq ne fun l => by simp only [kernel,of_apply,e]

theorem base_wedge (N : ℕ) : wedge (base N) = 1 := by
  induction N with
  | zero => exact Matrix.det_isEmpty
  | succ N ih =>
    unfold wedge bracket
    rw [Matrix.det_succ_row_zero,sum_eq_single 0]
    · have e : (kernel (base (N+1)) (base (N+1))).submatrix Fin.succ (0:Fin (N+1)).succAbove =
          kernel (base N) (base N) := by
        apply Matrix.ext
        intro i j
        simp [kernel,base,part]
      rw [e]
      change _ * _ * wedge (base N) = _
      rw [ih]; simp [kernel,base,part]
    · intro j _ hj
      simp [kernel,base,part,hj]
    · simp

theorem rows_cols {R : Type} [CommRing R] (A B : Matrix (Fin N) (Fin N) R) :
    (∑ i, (A.updateRow i (B i)).det) = ∑ j, (A.updateCol j (fun i => B i j)).det := by
  simp only [← cramer_transpose_apply,← cramer_apply,cramer_eq_adjugate_mulVec,
    ← adjugate_transpose,mulVec,dotProduct,transpose_apply]
  rw [sum_comm]

def shifted (v : State N) (k : ℕ) := Matrix.of fun i (j : Fin N) => part H (v i+k) j

theorem bump_rows (v : State N) (k : ℕ) :
    (∑ i, wedge (raise v i k)) =
    ∑ j, ((kernel v (base N)).updateCol j (fun i => part H (v i+k) j)).det := by
  trans ∑ i, ((kernel v (base N)).updateRow i (shifted v k i)).det
  · apply sum_congr rfl
    intro i _
    unfold wedge bracket
    apply congrArg Matrix.det
    apply Matrix.ext
    intro a b
    by_cases h : a = i <;> simp [h,updateRow_apply,kernel,base,raise,shifted]
  · exact rows_cols _ (shifted v k)

/-- Unitriangular elimination for an arbitrary right-hand side: if all the
sites 0..j occur, row j of Cramer's solution is given by the inverse series. -/
theorem cramer_low (v : State N) (j : Fin N) (u : ℕ → Sym)
    (occ : ∀ t ≤ j.val, ∃ i, v i = t) :
    ((kernel v (base N)).updateCol j (fun i => u (v i))).det =
      (kernel v (base N)).det * conv u E j := by
  let A := kernel v (base N)
  let z := A.cramer (fun i => u (v i))
  have step (t : ℕ) (ht : t ≤ j.val) :
      ∑ s : Fin N, part H t s * z s = A.det * u t := by
    obtain ⟨i,hi⟩ := occ t ht
    have e := congrFun (Matrix.mulVec_cramer A (fun i => u (v i))) i
    change (∑ s : Fin N, part H (v i) s * z s) = A.det * u (v i) at e
    rw [hi] at e
    exact e
  have c (s : Fin N) : (∑ t ∈ range (j.val+1), part H t s * E (j.val-t)) =
      if s = j then 1 else 0 := by
    change conv (fun i => part H i s) E j.val = _
    rw [conv_shift,part]
    simp only [inverse]
    split_ifs <;> first | rfl | exfalso; omega
  change z j = A.det * conv u E j
  calc
    z j = ∑ s : Fin N, (∑ t ∈ range (j.val+1), part H t s * E (j.val-t)) * z s := by
      simp only [c,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    _ = ∑ t ∈ range (j.val+1), (∑ s : Fin N, part H t s * z s) * E (j.val-t) := by
      simp only [Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro s _
      ring
    _ = _ := by
      rw [conv,Finset.mul_sum]
      apply sum_congr rfl
      intro t ht
      rw [step t (Nat.le_of_lt_succ (mem_range.mp ht)),mul_assoc]

/-- Newton power sum in complete variables. `newton_p` below also gives
the customary logarithmic derivative formula. -/
def power (k : ℕ) : Sym := ∑ j ∈ range k, conv (fun t => part H (t+k) j) E j

theorem bump (v : State N) {k : ℕ} (pos : 0 < k) (hk : k ≤ N) (occ : ∀ t < k, ∃ i, v i = t) :
    (∑ i, wedge (raise v i k)) = wedge v * power k := by
  rw [bump_rows,power,Finset.mul_sum]
  let f := fun j => ((kernel v (base N)).updateCol j (fun i => part H (v i+k) j)).det
  have hi (j : Fin N) (h : k ≤ j.val) (hp : 0 < k) : f j = 0 := by
    let j' : Fin N := ⟨j.val-k,by omega⟩
    have e : j' ≠ j := by intro e; have he := congrArg Fin.val e; dsimp [j'] at he; omega
    have eq : (fun i => part H (v i+k) j) = fun i => kernel v (base N) i j' := by
      funext i
      simp only [kernel,Matrix.of_apply,base,j',part,show j.val ≤ v i+k ↔ j.val-k ≤ v i by omega,
        show v i+k-j.val = v i-(j.val-k) by omega]
      rfl
    unfold f
    rw [eq]
    exact det_updateCol_eq_zero e
  change ∑ j, f j = _
  have h := sum_subset (filter_subset (fun j : Fin N => j.val < k) univ)
    (f := f) (by
      intro j _ hj
      exact hi j (by simpa using hj) pos)
  rw [← h]
  apply sum_bij (fun j _ => j.val)
  · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
  · intro i _ j _ eq; exact Fin.ext eq
  · intro b hb
    have e := mem_range.mp hb
    exact ⟨⟨b,by omega⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  · intro j hj
    have e := (mem_filter.mp hj).2
    exact cramer_low v j (fun t => part H (t+k) j) (fun t lt => occ t (by omega))

/-- The coefficient of z^k in zH'(z)/H(z), including power(0)=0. -/
theorem newton_p (k : ℕ) : power k = conv (fun i => (i:Sym)*H i) E k := by
  let a := fun i => H (k-i)*E i
  have e (j : ℕ) (hj : j < k) : conv (fun t => part H (t+k) j) E j =
      ∑ i ∈ range k, if i ≤ j then a i else 0 := by
    rw [← sum_filter, show (range k).filter (fun i => i ≤ j) = range (j+1) by
      ext i; simp; omega]
    rw [conv,← sum_range_reflect (fun t => part H (t+k) j * E (j-t))]
    apply sum_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    rw [Nat.add_sub_cancel,part,ite_eq_left (by omega),show j-i+k-j = k-i by omega,
      show j-(j-i) = i by omega]
  unfold power
  rw [sum_congr rfl (fun j hj => e j (mem_range.mp hj)),sum_comm,
    conv_comm,conv,sum_range_succ]
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,sum_const,show (range k).filter (fun j => i ≤ j) = Ico i k by
    ext j; simp [and_comm],Nat.card_Ico,nsmul_eq_mul]
  unfold a; ring
end Bonsai.JT
