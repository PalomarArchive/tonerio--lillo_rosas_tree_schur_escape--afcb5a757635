module

public import Record.Schur.Terminal

@[expose] public section

/-! Detect a nonzero class modulo (h_{d+1},...) without using generic
alphabets or an independence theorem for truncated symmetric polynomials.
Put h₁=1, h_k=X for k>1, all other positive complete generators zero. -/
noncomputable section
namespace Bonsai.Face
open JT Polynomial Matrix Finset HookProduct
variable {n t d h : ℕ} {l : List ℕ}

def symbol (t i : ℕ) : Polynomial ℚ :=
  if i = 1 then 1 else if i = t+1 then X else 0

def spike (t : ℕ) : Sym →+* Polynomial ℚ := MvPolynomial.eval₂Hom C (symbol t)

theorem spike_cut (le : t+1 ≤ d) (p : Sym) : spike t (cut d p) = spike t p := by
  have eq : (spike t).comp (cut d) = spike t := by
    apply MvPolynomial.ringHom_ext
    · intro x;simp
    · intro i
      rw [RingHom.comp_apply,cut,MvPolynomial.eval₂Hom_X']
      split
      · rfl
      · simp only [map_zero,spike,MvPolynomial.eval₂Hom_X',symbol,ite_eq_right (show i ≠ 1 by omega),
          ite_eq_right (show i ≠ t+1 by omega)]
  exact DFunLike.congr_fun eq p

theorem spike_H (t : ℕ) {i : ℕ} (hi : 0 < i) : spike t (H i) = symbol t i := by
  simp [H,hi.ne',spike]

theorem JThead (t a : ℕ) (r : List ℕ) (ha : t+1 ≤ a) :
    spike t (schurPoly (a::r)) = symbol t a * spike t (schurPoly r) := by
  let A := (spike t).mapMatrix (rows (a::r) (r.length+1))
  have sub : A.submatrix Fin.succ (0 : Fin (r.length+1)).succAbove =
      (spike t).mapMatrix (rows r r.length) := by
    apply Matrix.ext
    intro i j
    rw [Fin.succAbove_zero]
    change spike t (part H (row (a::r) (i.val+1)+(j.val+1)) (i.val+1)) =
      spike t (part H (row r i+j.val) i.val)
    rw [show row (a::r) (i.val+1) = row r i by simp [row],← add_assoc]
    simp only [part,Nat.add_le_add_iff_right,Nat.add_sub_add_right]
  rw [schurPoly,schurPoly,RingHom.map_det,RingHom.map_det]
  change A.det = _
  rw [Matrix.det_succ_row_zero,sum_eq_single 0]
  · rw [sub,Fin.val_zero,pow_zero,one_mul]
    congr 1
    change spike t (part H (a+0) 0) = _
    rw [part_zero,add_zero,spike_H t (by omega)]
  · intro j _ hj
    have e : A 0 j = 0 := by
      have p := (Fin.ne_iff_vne _ _).mp hj
      rw [Fin.val_zero] at p
      change spike t (part H (a+j.val) 0) = 0
      rw [part_zero,spike_H t (by omega),symbol,ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [e,mul_zero,zero_mul]
  · simp

theorem spike_constant (t : ℕ) (p : Sym) : eval 0 (spike t p) = eval 0 (spike 0 p) := by
  have eq : (Polynomial.evalRingHom 0).comp (spike t) = (Polynomial.evalRingHom 0).comp (spike 0) := by
    apply MvPolynomial.ringHom_ext
    · intro a;simp [spike]
    · intro i
      simp only [RingHom.comp_apply,spike,MvPolynomial.eval₂Hom_X',symbol]
      split_ifs <;> simp
  exact DFunLike.congr_fun eq p

theorem constant_column (t : ℕ) (l : List ℕ) (pos : ∀ x ∈ l, 0 < x) :
    eval 0 (spike t (schurPoly l)) = if ∀ x ∈ l, x = 1 then 1 else 0 := by
  rw [spike_constant]
  induction l with
  | nil => simp [schurPoly]
  | cons a r ih =>
    have e := pos a (by simp)
    rw [JThead 0 a r e,eval_mul,ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))]
    by_cases h : a=1
    · subst a;simp [symbol]
    · simp [symbol,h]

def read (t : ℕ) (l : List ℕ) : ℚ := (spike t (schurPoly l)).coeff (if t=0 then 0 else 1)

theorem spike_one (t : ℕ) (a : ℕ) (r : List ℕ) (ha : t+1 ≤ a) (pos : ∀ x ∈ r, 0 < x) :
    read t (a::r) = if a=t+1 ∧ (∀ x ∈ r, x=1) then 1 else 0 := by
  rw [read,JThead _ _ _ ha]
  by_cases h : a=t+1
  · subst a
    by_cases z : t=0
    · subst t
      simp only [symbol,zero_add,ite_true,one_mul,coeff_zero_eq_eval_zero,true_and]
      exact constant_column 0 r pos
    · have h' : t+1 ≠ 1 := by omega
      simp only [symbol,ite_eq_right h',ite_true,ite_eq_right z,true_and]
      rw [show 1=(0+1:ℕ) by rfl,coeff_X_mul,coeff_zero_eq_eval_zero]
      exact constant_column t r pos
  · simp [symbol,h,show a≠1 by omega]

theorem rows_all_ones {r : List ℕ} (h : ∀ x ∈ r, x = 1) : r = List.replicate r.sum 1 := by
  induction r with
  | nil => rfl
  | cons x s ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [hx,List.sum_cons,add_comm,List.replicate_succ]
    exact congrArg (List.cons 1) hs

theorem own_spike (t b : ℕ) : read t ((t+1)::List.replicate b 1) = 1 := by
  rw [spike_one _ _ _ le_rfl (by simp)];simp

theorem other_spike {a : ℕ} (p : PartitionOf n l) (h : a+1 ≤ row l 0)
    (ne : l ≠ (a+1)::List.replicate (n-(a+1)) 1) : read a l = 0 := by
  cases l with
  | nil => simp [row] at h
  | cons x r =>
    change a+1 ≤ x at h
    rw [spike_one _ _ _ h (fun i hi => p.2.2 i (List.mem_cons_of_mem _ hi))]
    apply ite_eq_right
    rintro ⟨rfl,hh⟩
    apply ne
    rw [← p.1,List.sum_cons,Nat.add_sub_cancel_left]
    exact congrArg (List.cons _) (rows_all_ones hh)

theorem cut_live (F : Forest h) (lt : t < size F) (bd : t+1 ≤ d)
    (short : ∀ l, PartitionOf (size F) l → row l 0 < t+1 → schur F l = 0)
    (ne : coef F t ≠ 0) : cut d (record F) ≠ 0 := by
  intro zero
  have eq : spike t (record F) = 0 := by rw [← spike_cut bd,zero,map_zero]
  let L := (t+1):: List.replicate (size F-(t+1)) 1
  have mem : L ∈ diagrams (size F) := by
    apply mem_diagrams.mpr
    have p := Harmonic.hook_partition t (size F-(t+1))
    rwa [Nat.add_sub_of_le lt] at p
  have e : (spike t (record F)).coeff (if t=0 then 0 else 1) = coef F t := by
    rw [record_expansion,map_sum]
    have g (l : List ℕ) : (spike t (MvPolynomial.C (schur F l)*schurPoly l)).coeff
        (if t=0 then 0 else 1) = schur F l * read t l := by
      rw [map_mul,show spike t (MvPolynomial.C (schur F l)) = C (schur F l) by simp [spike],coeff_C_mul];rfl
    have all (s : Finset (List ℕ)) :
        (∑ l ∈ s, spike t (MvPolynomial.C (schur F l)*schurPoly l)).coeff (if t=0 then 0 else 1) =
        ∑ l ∈ s, schur F l * read t l := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert l s h ih => rw [sum_insert h,sum_insert h,coeff_add,g,ih]
    rw [all,sum_eq_single_of_mem L mem]
    · unfold L;rw [own_spike,mul_one]; rfl
    · intro l hl n
      have p := mem_diagrams.mp hl
      rcases lt_or_ge (row l 0) (t+1) with h|h
      · rw [short _ p h,zero_mul]
      · rw [other_spike p h n,mul_zero]
  rw [eq,coeff_zero] at e
  exact ne e.symm
end Bonsai.Face
