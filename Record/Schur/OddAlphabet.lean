module

public import Record.Schur.Permanent
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Specialize to one ordinary variable X and d odd variables equal to one.
Prove coefficientwise positivity of every ordinary Jacobi–Trudi determinant
by elementary row operations and induction on the number of odd variables. -/
noncomputable section
namespace Bonsai.Alphabet
open JT Polynomial Matrix Finset
abbrev Pol := Polynomial ℚ

def Nonneg (p : Pol) := ∀ i, 0 ≤ p.coeff i

theorem pos_zero : Nonneg 0 := fun i => by simp
theorem pos_one : Nonneg 1 := fun i => by simp [Polynomial.coeff_one];split <;> norm_num

theorem Nonneg.add {p q : Pol} (hp : Nonneg p) (hq : Nonneg q) : Nonneg (p+q) :=
  fun i => by rw [coeff_add]; exact add_nonneg (hp _) (hq _)

theorem Nonneg.scale {p : Pol} {a : ℚ} (hp : Nonneg p) (ha : 0 ≤ a) : Nonneg (C a*p) := by
  intro i; rw [coeff_C_mul];exact mul_nonneg ha (hp _)

theorem pos_sum {ι : Type} (s : Finset ι) (f : ι → Pol) (h : ∀ i ∈ s, Nonneg (f i)) :
    Nonneg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pos_zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Series [t^n](1+t)^d/(1−Xt). -/
def complete : ℕ → ℕ → Pol
  | 0,n => X^n
  | _+1,0 => 1
  | d+1,n+1 => complete d (n+1)+complete d n

@[simp] theorem complete_zero (d : ℕ) : complete d 0 = 1 := by cases d <;> simp [complete]

def entry (d a j : ℕ) : Pol := if j ≤ a then complete d (a-j) else 0

def spec (d : ℕ) : Sym →+* Pol := MvPolynomial.eval₂Hom C (complete d)

@[simp] theorem spec_H (d n : ℕ) : spec d (H n) = complete d n := by
  by_cases e : n = 0
  · subst n;simp
  · simp [H,e,spec]

theorem spec_part (d n k : ℕ) : spec d (part H n k) = entry d n k := by
  by_cases e : k ≤ n <;> simp [part,entry,e]

theorem entry_step (d a j : ℕ) : entry (d+1) (a+1) j = entry d (a+1) j+entry d a j := by
  unfold entry
  by_cases le : j ≤ a
  · rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left le,
      show a+1-j=a-j+1 by omega,complete]
  · by_cases e : j=a+1
    · subst j;simp
    · simp [le,show ¬j ≤ a+1 by omega]

variable {N : ℕ}

def toe (d : ℕ) (v : State N) : Matrix (Fin N) (Fin N) Pol := Matrix.of fun i j => entry d (v i) j

theorem base_positive (v : State N) (p : StrictMono v) : Nonneg (toe 0 v).det := by
  induction N with
  | zero => rw [det_isEmpty];exact pos_one
  | succ N ih =>
    by_cases z : v 0 = 0
    · let w : State N := fun i => v i.succ - 1
      have pw : StrictMono w := by
        intro i j h
        have g := p (Fin.succ_lt_succ_iff.mpr h)
        have k := p (Fin.succ_pos i)
        unfold w;omega
      have e : (toe 0 v).submatrix Fin.succ (0:Fin (N+1)).succAbove = toe 0 w := by
        apply Matrix.ext
        intro i j
        have k := p (Fin.succ_pos i)
        simp only [toe,submatrix_apply,of_apply,Fin.succAbove_zero,Fin.val_succ,w,entry]
        split_ifs <;> first | rfl | congr 1;omega
      rw [Matrix.det_succ_row_zero,sum_eq_single 0]
      · rw [e]
        simpa [toe,z,entry] using ih w pw
      · intro j _ hj
        simp [toe,z,entry,hj]
      · simp
    · cases N with
      | zero =>
        erw [Matrix.det_fin_one]
        simp [toe,entry,complete]
        intro k;rw [coeff_X_pow];split <;> norm_num
      | succ N =>
        let A := toe 0 v
        have he : (fun i => A i 0) = (X:Pol) • (fun i => A i 1) := by
          funext i
          have t : 0 < v i := lt_of_lt_of_le (Nat.pos_of_ne_zero z) (p.monotone (Fin.zero_le i))
          simp only [A,toe,of_apply,Pi.smul_apply,smul_eq_mul,entry,Fin.val_zero,
            Fin.val_one,Nat.zero_le,ite_true,Nat.sub_zero,complete]
          erw [ite_eq_left (show 1 ≤ v i from t),← pow_succ',Nat.sub_add_cancel t]
        change Nonneg A.det
        have hd : A.det = 0 := by
          calc
            _ = (A.updateCol 0 (fun i => A i 0)).det := by rw [Matrix.updateCol_eq_self]
            _ = _ := by rw [he,det_updateCol_smul,det_updateCol_eq_zero (by simp : (1:Fin (N+2)) ≠ 0),mul_zero]
        rw [hd];exact pos_zero

/-- Upgrade a subset of rows from d to d+1. -/
def mix (d : ℕ) (s : Finset (Fin N)) (v : State N) : Matrix (Fin N) (Fin N) Pol :=
  Matrix.of fun i j => entry (if i ∈ s then d+1 else d) (v i) j

theorem mixed_positive (d : ℕ) (base : ∀ v : State N, StrictMono v → Nonneg (toe d v).det)
    (s : Finset (Fin N)) (v : State N) (p : StrictMono v) : Nonneg (mix d s v).det := by
  induction n : s.card using Nat.strong_induction_on generalizing s v with
  | ind m ih =>
    rcases s.eq_empty_or_nonempty with z|hs
    · subst s;simpa [mix,toe] using base v p
    let i := s.min' hs
    have hi : i ∈ s := min'_mem _ hs
    let r := s.erase i
    have lt : r.card < m := by
      rw [← n]; exact card_erase_lt_of_mem hi
    have prev := ih _ lt r v p rfl
    by_cases hz : v i = 0
    · have e : mix d s v = mix d r v := by
        apply Matrix.ext
        intro a b
        by_cases h : a=i
        · subst a; simp [mix,hz,entry,apply_ite]
        · simp [mix,r,h]
      rw [e];exact prev
    obtain ⟨k,hk⟩ : ∃ k, v i=k+1 := ⟨v i-1,by omega⟩
    let u := Function.update v i k
    have e : mix d s v = (mix d r v).updateRow i (mix d r v i + mix d r u i) := by
      apply Matrix.ext
      intro a b
      by_cases h : a=i
      · subst a
        simp [mix,Matrix.updateRow_apply,r,hi,hk,u,entry_step]
      · simp [mix,Matrix.updateRow_apply,r,h]
    have e' : (mix d r v).updateRow i (mix d r u i) = mix d r u := by
      apply Matrix.ext
      intro a b
      by_cases h : a=i
      · subst a; simp
      · simp [mix,Matrix.updateRow_apply,u,h]
    rw [e,det_updateRow_add,updateRow_eq_self,e']
    apply prev.add
    by_cases collision : ∃ j < i, v j = k
    · obtain ⟨j,hj,hv⟩ := collision
      have notMem : j ∉ s := fun h => hj.not_ge (s.min'_le _ h)
      have eq : mix d r u j = mix d r u i := by
        funext b
        simp [mix,r,notMem,hj.ne,u,hv]
      rw [det_zero_of_row_eq hj.ne eq]
      exact pos_zero
    · apply ih _ lt r u _ rfl
      intro a b hab
      by_cases ha : a=i
      · subst a
        have e := p hab
        simp only [u,Function.update_self,Function.update_of_ne hab.ne.symm]
        omega
      by_cases hb : b=i
      · subst b
        have ne : v a ≠ k := fun e => collision ⟨a,hab,e⟩
        have h := p hab
        simp only [u,Function.update_self,Function.update_of_ne ha]
        omega
      simp only [u,Function.update_of_ne ha,Function.update_of_ne hb]; exact p hab

theorem toe_positive (d : ℕ) (v : State N) (p : StrictMono v) : Nonneg (toe d v).det := by
  induction d generalizing v with
  | zero => exact base_positive _ p
  | succ d ih => simpa [mix,toe] using mixed_positive d ih univ v p

theorem schur_positive (d : ℕ) {n : ℕ} {l : List ℕ} (p : PartitionOf n l) :
    Nonneg (spec d (schurPoly l)) := by
  rw [← beta_wedge l (length_bound p),wedge,bracket,RingHom.map_det]
  have e : (spec d).mapMatrix (kernel (beta n l) (base n)) = toe d (beta n l) := by
    apply Matrix.ext
    intro i j
    exact spec_part _ _ _
  rw [e];exact toe_positive d _ (beta_mono p _)

theorem record_nonneg {h : ℕ} (d : ℕ) {F : Forest h} (hF : SchurPositive F) :
    Nonneg (spec d (record F)) := by
  rw [record_expansion,map_sum]
  apply pos_sum
  intro l hl
  have h := mem_diagrams.mp hl
  rw [map_mul,show spec d (MvPolynomial.C (schur F l)) = C (schur F l) by simp [spec]]
  exact (schur_positive d h).scale (hF l h)
end Bonsai.Alphabet
