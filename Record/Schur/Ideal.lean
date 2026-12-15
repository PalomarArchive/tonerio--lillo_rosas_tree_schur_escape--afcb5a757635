module

public import Record.Schur.LongTwig
public import Record.Schur.Corners

@[expose] public section

/-! A face-separation principle in the free complete ring. If a positive
expansion vanishes on d equal odd variables it vanishes identically modulo
(h_{d+1},h_{d+2},...). The same holds after any number of singleton Hall
derivatives. This is the part needed to handle unknown, even negative partners. -/
noncomputable section
namespace Bonsai.Face
open JT Alphabet MvPolynomial Finset
open scoped Classical
variable {n d h : ℕ}

def point (d : ℕ) : Sym →+* ℚ := (Polynomial.evalRingHom 0).comp (spec d)

def cut (d : ℕ) : Sym →+* Sym := eval₂Hom C (fun j => if j ≤ d then X j else 0)

@[simp] theorem cut_C (d : ℕ) (c : ℚ) : cut d (C c) = C c := by simp [cut]
@[simp] theorem point_C (d : ℕ) (c : ℚ) : point d (C c) = c := by simp [point,spec]

theorem extinct (d j : ℕ) (h : d < j) : Polynomial.eval 0 (complete d j) = 0 := by
  induction d generalizing j with
  | zero => rw [complete,Polynomial.eval_pow,Polynomial.eval_X,zero_pow h.ne']
  | succ d ih =>
    cases j with
    | zero => omega
    | succ j => rw [complete,Polynomial.eval_add,ih _ (by omega),ih _ (by omega),add_zero]

theorem point_cut (d : ℕ) (p : Sym) : point d (cut d p) = point d p := by
  have eq : (point d).comp (cut d) = point d := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      rw [RingHom.comp_apply,cut,eval₂Hom_X']
      split
      · rfl
      · rename_i h
        rw [map_zero]
        symm
        simpa [point,spec] using extinct d i (not_le.mp h)
  exact DFunLike.congr_fun eq p

theorem eps_cut (d : ℕ) (p : Sym) : eps (cut d p) = eps p := by
  have eq : eps.comp (cut d) = eps := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      rw [RingHom.comp_apply,cut,eval₂Hom_X']
      split <;> simp [eps]
  exact DFunLike.congr_fun eq p

theorem width_zero {l : List ℕ} (w : d < row l 0) : cut d (schurPoly l) = 0 := by
  have lt : 0 < l.length := by
    by_contra! z
    rw [row_zero z] at w;omega
  rw [schurPoly,RingHom.map_det]
  apply Matrix.det_eq_zero_of_row_eq_zero (⟨0,lt⟩ : Fin l.length)
  intro j
  change cut d (part H (row l 0+j.val) 0) = 0
  rw [part_zero,H,ite_eq_right (by omega),cut,eval₂Hom_X',ite_eq_right (by omega)]

def Good (d : ℕ) (p : Sym) : Prop := 0 ≤ point d p ∧ (point d p = 0 → cut d p = 0)

theorem Good.zero (d : ℕ) : Good d 0 := by simp [Good]

theorem Good.add {f g : Sym} (h : Good d f) (p : Good d g) : Good d (f+g) := by
  unfold Good at *
  rw [map_add,map_add]
  exact ⟨add_nonneg h.1 p.1,fun e => by rw [h.2 (by linarith [p.1,h.1]),p.2 (by linarith [h.1,p.1]),add_zero]⟩

theorem Good.scalar {f : Sym} (h : Good d f) {x : ℚ} (hx : 0 ≤ x) : Good d (C x*f) := by
  unfold Good at *
  rw [map_mul,map_mul,point_C,cut_C]
  refine ⟨mul_nonneg hx h.1,?_⟩
  intro z
  rcases mul_eq_zero.mp z with e|e
  · rw [e,map_zero,zero_mul]
  · rw [h.2 e,mul_zero]

theorem Good.sum {ι : Type} (s : Finset ι) (f : ι → Sym) (p : ∀ i ∈ s, Good d (f i)) :
    Good d (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Good.zero _
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (p i (mem_insert_self ..)).add (ih fun j hj => p j (mem_insert_of_mem hj))

def diff : ℕ → Sym → Sym
  | 0,p => p
  | i+1,p => diff i (delta 1 p)

@[simp] theorem diff_zero (r : ℕ) : diff r 0 = 0 := by induction r <;> simp_all [diff]
@[simp] theorem diff_scalar (r : ℕ) (c : ℚ) (p : Sym) : diff r (C c*p) = C c * diff r p := by
  induction r generalizing p <;> simp_all [diff,d_left]
@[simp] theorem diff_add (r : ℕ) (p q : Sym) : diff r (p+q) = diff r p+diff r q := by
  induction r generalizing p q <;> simp_all [diff]

theorem diff_sum {ι : Type} (r : ℕ) (s : Finset ι) (f : ι → Sym) :
    diff r (∑ i ∈ s, f i) = ∑ i ∈ s, diff r (f i) := by
  induction s using Finset.induction_on <;> simp_all

theorem good_schur (d r : ℕ) {l : List ℕ} (p : PartitionOf n l) : Good d (diff r (schurPoly l)) := by
  induction r generalizing n l with
  | zero =>
    rw [diff]
    refine ⟨(schur_positive d p).ev,?_⟩
    by_cases bd : row l 0 ≤ d
    · intro e
      have he := odd_strict d p bd
      change 1 ≤ point d (schurPoly l) at he
      linarith
    · exact fun _ => width_zero (not_le.mp bd)
  | succ r ih =>
    rw [diff,← beta_wedge l (length_bound p),delta_corner,diff_sum]
    apply Good.sum
    intro i _
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [corner]
      split
      · rw [diff_zero];exact .zero _
      · rename_i hn
        by_cases h : Function.Injective (dec (beta (n+1) l) i)
        · have t := dec_strict (beta_mono p _) i h
          obtain ⟨u,hu,e⟩ := corner_shape (beta_sum p le_rfl) i (Nat.pos_of_ne_zero hn) t
          have pm := mem_diagrams.mp hu
          rw [← e,beta_wedge _ ((length_bound pm).trans (by omega))]
          exact ih pm
        · rw [wedge_repeat _ h,diff_zero];exact .zero _

theorem good_record {F : Forest h} (ok : SchurPositive F) (d r : ℕ) :
    Good d (diff r (record F)) := by
  rw [record_expansion,diff_sum]
  apply Good.sum
  intro l hl
  rw [diff_scalar]
  exact (good_schur d r (mem_diagrams.mp hl)).scalar (ok l (mem_diagrams.mp hl))

theorem first_product (r : ℕ) (p q : Sym) (h0 : ∀ j < r, cut d (diff j q) = 0) :
    cut d (diff r (p*q)) = cut d p * cut d (diff r q) := by
  induction r generalizing p q with
  | zero => rw [diff,diff,map_mul]
  | succ r ih =>
    rw [diff,d_mul,diff_add,map_add,ih _ _ (fun j hj => h0 j (by omega)),h0 r (by omega),
      mul_zero,zero_add,ih _ _ (fun j hj => h0 (j+1) (by omega)),diff]

theorem coeff_product (F : Forest h) (q : Sym) (m : ℕ →₀ ℕ) :
    (record F * q).coeff m = R F (fun μ => (powerWord μ * q).coeff m) := by
  rw [record,mul_assoc,← Multiset.sum_map_mul_right,coeff_C_mul,coeff_multiset,scale_words,
    inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem record_mul (F G : Forest h) : record (F+G) = record F * record G := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_product,show record (F+G) = record (F+G)*1 by simp,coeff_product]
  have inv : Invariant (fun μ => (powerWord μ * 1).coeff m) := by
    intro μ ν e
    exact congrArg (fun p : Sym => (p*1).coeff m) (show powerWord μ = powerWord ν from (e.map power).prod_eq)
  rw [join_record F G _ inv]
  apply Moves.R_congr
  intro μ _
  rw [mul_comm (powerWord μ),coeff_product]
  apply Moves.R_congr
  intro ν _
  simp [powerWord,mul_comm]
end Bonsai.Face
