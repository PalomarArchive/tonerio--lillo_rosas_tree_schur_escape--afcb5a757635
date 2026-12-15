module

public import Record.Schur.Diagrams
public import Record.Schur.Edges

@[expose] public section

/-! Exact *polynomial* Frobenius expansion and literal commutative record sum.
The proof does not assume orthogonality or a character table. -/
noncomputable section
namespace Bonsai.JT
open Finset MvPolynomial Literal
open scoped Classical
variable {n h : ℕ} {l : List ℕ}

theorem straighten (w : State n) (hw : Function.Injective w)
    (weight : (∑ i, w i) = (∑ i, base n i) + n) :
    wedge w = ∑ l ∈ diagrams n, C (eps (bracket (beta n l) w)) * schurPoly l := by
  obtain ⟨l,hl,e⟩ := sort_state hw weight
  have p := mem_diagrams.mp hl
  rw [sum_eq_single_of_mem l hl]
  · rw [← beta_wedge l (length_bound p),matching hw e]
  · intro r hr ne
    have q := mem_diagrams.mp hr
    have g : univ.image (beta n r) ≠ univ.image w := fun e' =>
      ne (beta_unique q p le_rfl (e'.trans e.symm))
    rw [mismatch (beta_mono q n).injective hw g,map_zero,zero_mul]

theorem packet_coefficient {μ : List ℕ} (p : PartitionOf μ.sum l) (hp : ∀ j ∈ μ, 0 < j) :
    character l μ = ((packets μ (base μ.sum)).map (fun w => eps (bracket (beta μ.sum l) w))).sum := by
  rw [character_jacobi p μ hp,← beta_wedge l (length_bound p)]
  exact hall_packet _ _ μ hp

/-- Frobenius formula by an actual finite expansion in the ordinary row
Jacobi–Trudi polynomials. The case μ=[] gives 1=s_∅. -/
theorem frobenius (μ : List ℕ) (hp : ∀ j ∈ μ, 0 < j) :
    powerWord μ = ∑ l ∈ diagrams μ.sum, C (character l μ)*schurPoly l := by
  rw [multiply_cycles μ hp le_rfl]
  trans ((packets μ (base μ.sum)).map fun w =>
    ∑ l ∈ diagrams μ.sum, C (eps (bracket (beta μ.sum l) w)) * schurPoly l).sum
  · apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro w hw
    obtain ⟨hi,he⟩ := packet_spec (show Function.Injective (base μ.sum) from Fin.val_injective) hw
    exact straighten _ hi he
  · rw [Multiset.sum_map_sum]
    apply sum_congr rfl
    intro l hl
    rw [packet_coefficient (mem_diagrams.mp hl) hp,map_multiset_sum,Multiset.map_map,
      Multiset.sum_map_mul_right]
    rfl

def record (F : Forest h) : Sym :=
  C (((size F).factorial:ℚ)⁻¹) * ((words (size F) F).map powerWord).sum

/-- The full polynomial expansion of R, with exactly the exported coefficients. -/
theorem record_expansion (F : Forest h) :
    record F = ∑ l ∈ diagrams (size F), C (schur F l) * schurPoly l := by
  have inv : (words (size F) F).map powerWord =
      (words (size F) F).map fun μ => ∑ l ∈ diagrams (size F), C (character l μ) * schurPoly l := by
    apply Multiset.map_congr rfl
    intro μ hm
    obtain ⟨e,_,hp⟩ := (words_spec F).2 _ hm
    rw [frobenius μ hp,e]
  rw [record,inv,Multiset.sum_map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  rw [Multiset.sum_map_mul_right,← mul_assoc]
  have e := congrArg (C : ℚ →+* Sym) (scale_words (size F) F (character l))
  rw [map_multiset_sum,Multiset.map_map] at e
  change C _ * ((words (size F) F).map (C ∘ character l)).sum * _ = _
  rw [e,← map_mul,inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem record_eval (F : Forest h) (z : ℕ → ℚ) :
    MvPolynomial.eval z (record F) = powerSum F (fun k => MvPolynomial.eval z (power k)) := by
  rw [record,map_mul,eval_C,map_multiset_sum,Multiset.map_map]
  have e : (MvPolynomial.eval z) ∘ powerWord =
      fun μ : List ℕ => (μ.map fun k => MvPolynomial.eval z (power k)).prod := by
    funext μ
    simp [powerWord,map_list_prod,Function.comp_def]
  rw [e,scale_words,inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem coeff_multiset {ι : Type} (s : Multiset ι) (f : ι → Sym) (m : ℕ →₀ ℕ) :
    (s.map f).sum.coeff m = (s.map fun i => (f i).coeff m).sum := by
  induction s using Multiset.induction_on <;> simp_all

variable {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop} {F : Forest h}

theorem record_literal (M : Realizes a univ F) :
    record F = C (((size F).factorial:ℚ)⁻¹) * ∑ L : Equiv.Perm V, powerWord (edgeWord a univ L) := by
  rw [record]
  congr 1
  apply MvPolynomial.ext
  intro m
  rw [coeff_multiset,coeff_sum,scale_words]
  change (↑(size F).factorial : ℚ)*R F (fun μ => (powerWord μ).coeff m) = _
  simp_rw [edgeWord_eq M]
  exact (permutation_sum M (fun μ => (powerWord μ).coeff m)).symm

/-- End-to-end bridge: labels → record edges → components → normalized power
sums → genuine complete-function determinants, not determinants of expectations. -/
theorem literal_expansion (M : Realizes a univ F) :
    C (((size F).factorial:ℚ)⁻¹) * (∑ L : Equiv.Perm V, powerWord (edgeWord a univ L)) =
      ∑ l ∈ diagrams (size F), C (schur F l) *
        (Matrix.of fun (i j : Fin l.length) =>
          if i.val ≤ row l i + j.val then H (row l i + j.val - i.val) else 0).det := by
  rw [← record_literal M]
  exact record_expansion F
end Bonsai.JT
