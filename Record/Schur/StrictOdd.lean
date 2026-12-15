module

public import Record.Schur.OddTransform

@[expose] public section

/-! Strict positivity of the d-odd-variable specialization on every shape
of width at most d. A constructive determinant proof (one lowering step per
odd variable), without tableau theory. -/
noncomputable section
namespace Bonsai.Alphabet
open JT Matrix Polynomial Finset
variable {N : ℕ}

theorem Nonneg.ev {p : Pol} (h : Nonneg p) : 0 ≤ eval 0 p := by
  rw [← coeff_zero_eq_eval_zero];exact h _

theorem mixed_step (d : ℕ) (v w : State N) (s : Finset (Fin N))
    (hv : StrictMono v) (hw : StrictMono w)
    (close : ∀ i, v i = w i ∨ (i ∈ s ∧ v i = w i + 1)) :
    eval 0 (toe d w).det ≤ eval 0 (mix d s v).det := by
  induction n : s.card using Nat.strong_induction_on generalizing s v with
  | ind m ih =>
    rcases s.eq_empty_or_nonempty with z|hs
    · subst s
      have e : v = w := funext fun i => (close i).resolve_right (by simp)
      subst v;simp [mix,toe]
    let i := s.min' hs
    have hi : i ∈ s := min'_mem _ hs
    let r := s.erase i
    have lt : r.card < m := by rw [← n];exact card_erase_lt_of_mem hi
    have keep (a : Fin N) (h : a ≠ i) : v a = w a ∨ (a ∈ r ∧ v a = w a+1) :=
      (close a).imp_right fun e => ⟨mem_erase.mpr ⟨h,e.1⟩,e.2⟩
    by_cases hz : v i = 0
    · have e : mix d s v = mix d r v := by
        apply Matrix.ext
        intro a b
        by_cases h : a=i
        · subst a;simp [mix,hz,entry,apply_ite]
        · simp [mix,r,h]
      rw [e]
      apply ih _ lt (s:=r) (v:=v) hv _ rfl
      intro j
      by_cases g : j=i
      · subst j; exact .inl ((close i).resolve_right (by omega))
      · exact keep j g
    obtain ⟨k,hk⟩ : ∃ k, v i = k+1 := ⟨v i-1,by omega⟩
    let u := Function.update v i k
    have up : mix d s v = (mix d r v).updateRow i (mix d r v i + mix d r u i) := by
      apply Matrix.ext
      intro a b
      by_cases h : a=i
      · subst a; simp [mix,r,hi,hk,u,entry_step]
      · simp [mix,r,h]
    have down : (mix d r v).updateRow i (mix d r u i) = mix d r u := by
      apply Matrix.ext
      intro a b
      by_cases h : a=i
      · subst a; simp
      · simp [mix,u,h]
    rw [up,Matrix.det_updateRow_add,updateRow_eq_self,down,eval_add]
    have mp (x : State N) (hx : StrictMono x) : 0 ≤ eval 0 (mix d r x).det :=
      (mixed_positive d (toe_positive d) r x hx).ev
    by_cases collision : ∃ j < i, v j = k
    · obtain ⟨j,hj,hv'⟩ := collision
      have notMem : j ∉ s := fun h => hj.not_ge (s.min'_le _ h)
      have eq : mix d r u j = mix d r u i := by
        funext b; simp [mix,r,notMem,hj.ne,u,hv']
      have e := (close j).resolve_right (fun z => notMem z.1)
      have h := hw hj
      rw [det_zero_of_row_eq hj.ne eq,eval_zero,add_zero]
      apply ih _ lt (s:=r) (v:=v) hv _ rfl
      intro a
      by_cases h : a=i
      · subst a; exact .inl ((close i).resolve_right (by omega))
      · exact keep _ h
    · have hu : StrictMono u := by
        intro a b hab
        by_cases ha : a=i
        · subst a
          have h := hv hab
          simp only [u,Function.update_self,Function.update_of_ne hab.ne.symm];omega
        by_cases hb : b=i
        · subst b
          have ne : v a ≠ k := fun e => collision ⟨a,hab,e⟩
          have h := hv hab
          simp only [u,Function.update_self,Function.update_of_ne ha];omega
        simp only [u,Function.update_of_ne ha,Function.update_of_ne hb];exact hv hab
      rcases close i with eq | ⟨_,eq⟩
      · apply le_add_of_le_of_nonneg _ (mp u hu)
        apply ih _ lt (s:=r) (v:=v) hv _ rfl
        intro a
        by_cases e : a=i
        · subst a;exact .inl eq
        · exact keep _ e
      · apply le_add_of_nonneg_of_le (mp v hv)
        apply ih _ lt (s:=r) (v:=u) hu _ rfl
        intro a
        by_cases e : a=i
        · subst a;exact .inl (by simp [u];omega)
        · rw [show u a = v a by simp [u,e]]; exact keep _ e

theorem toe_strict (d : ℕ) (v : State N) (hv : StrictMono v)
    (bd : ∀ i, v i ≤ i.val+d) : 1 ≤ eval 0 (toe d v).det := by
  induction d generalizing v with
  | zero =>
    have he : v = base N := by
      funext i
      exact le_antisymm (by simpa [base] using bd i) (start_le hv _)
    have r := congrArg (spec 0) (base_wedge N)
    rw [wedge,bracket,RingHom.map_det,map_one] at r
    have e : (spec 0).mapMatrix (kernel (base N) (base N)) = toe 0 (base N) := by
      apply Matrix.ext
      intro i j;exact spec_part _ _ _
    rw [e] at r
    rw [he,r,eval_one]
  | succ d ih =>
    let w : State N := fun i => max i.val (v i - 1)
    have hw : StrictMono w := by
      intro i j h
      have h1 := hv h
      have h2 : i.val < j.val := h
      unfold w;omega
    have cw (i : Fin N) : v i = w i ∨ i ∈ (univ:Finset (Fin N)) ∧ v i = w i + 1 := by
      have u := start_le hv i
      simp only [mem_univ,true_and,w];omega
    have z := mixed_step d v w univ hv hw cw
    have e : mix d univ v = toe (d+1) v := by simp [mix,toe]
    rw [e] at z
    exact (ih w hw (fun i => by have := bd i;unfold w;omega)).trans z

theorem odd_strict (d : ℕ) {n : ℕ} {l : List ℕ} (p : PartitionOf n l) (bd : row l 0 ≤ d) :
    1 ≤ eval 0 (spec d (schurPoly l)) := by
  rw [← beta_wedge l (length_bound p),wedge,bracket,RingHom.map_det]
  have e : (spec d).mapMatrix (kernel (beta n l) (base n)) = toe d (beta n l) := by
    apply Matrix.ext
    intro i j; exact spec_part _ _ _
  rw [e]
  apply toe_strict _ _ (beta_mono p n)
  intro i
  have r := row_mono p.2.1 (Nat.zero_le i.rev.val)
  unfold beta;omega

theorem odd_zero_excludes {h : ℕ} {F : Forest h} (d : ℕ)
    (e : eval 0 (spec d (record F)) = 0) {l : List ℕ} (p : PartitionOf (size F) l)
    (bd : row l 0 ≤ d) (ne : schur F l ≠ 0) : ¬SchurPositive F := by
  intro ok
  have c : 0 < schur F l := lt_of_le_of_ne (ok _ p) ne.symm
  rw [record_expansion,map_sum] at e
  change (Polynomial.evalRingHom 0) _ = (0:ℚ) at e
  rw [map_sum] at e
  have eq (u : List ℕ) : (Polynomial.evalRingHom 0) (spec d (MvPolynomial.C (schur F u)*schurPoly u)) =
      schur F u * eval 0 (spec d (schurPoly u)) := by
    rw [map_mul,show spec d (MvPolynomial.C (schur F u)) = C (schur F u) by simp [spec]]
    exact (show eval 0 (C (schur F u)*spec d (schurPoly u)) = _ by rw [eval_mul,eval_C])
  simp only [eq] at e
  have le : schur F l * eval 0 (spec d (schurPoly l)) ≤
      ∑ u ∈ diagrams (size F), schur F u * eval 0 (spec d (schurPoly u)) := by
    apply single_le_sum _ (mem_diagrams.mpr p)
    intro i hi
    exact mul_nonneg (ok i (mem_diagrams.mp hi)) (schur_positive d (mem_diagrams.mp hi)).ev
  exact (mul_pos c (lt_of_lt_of_le zero_lt_one (odd_strict d p bd))).not_ge (le.trans_eq e)
end Bonsai.Alphabet
