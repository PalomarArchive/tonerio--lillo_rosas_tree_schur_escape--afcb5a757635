module

public import Record.Broom.Rule
public import Record.Colour
public import Record.Shapes

/-! Homogeneity and alternation on the two lists of Frobenius coordinates. -/

@[expose] public section
noncomputable section
namespace Bonsai.Moves
open Multiset
variable {h d : ℕ}

def weight (a b : Vec d) : ℕ := (∑ i, a i) + (∑ i, b i) + d

theorem homogeneous {a b : Vec d} {s : Degrees d} (ne : minor a b s ≠ 0) :
    degree s = weight a b := by
  rw [minor, Matrix.det_apply'] at ne
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  have nz := (mul_ne_zero_iff.mp hσ).2
  have e (i : Fin d) : s.1 (σ i) + s.2 i = a (σ i) + b i + 1 := by
    have u := Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ _)
    rw [Matrix.of_apply, hook] at u
    split at u
    · omega
    · contradiction
  have r := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
  simpa only [Finset.sum_add_distrib, Equiv.sum_comp σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, weight, degree] using r

theorem wrong_size (F : Forest h) (a b : Vec d) (ne : weight a b ≠ size F) :
    spectrum F d a b = 0 := by
  apply mul_left_cancel₀ (show ((size F).factorial:ℚ) ≠ 0 by positivity)
  change _ * R F (fun μ => distribute μ (minor a b)) = _
  rw [← total_law, mul_zero, total]
  have eq : (marks d F).map (fun m => (m.2:ℚ) * minor a b m.1) =
      (marks d F).map (fun _ => (0:ℚ)) := by
    apply map_congr rfl
    intro m hm
    have z : minor a b m.1 = 0 := by
      by_contra u
      exact ne ((homogeneous u).symm.trans (marks_spec F m hm).1)
    rw [z, mul_zero]
  rw [eq, map_const', sum_replicate, smul_zero]

private theorem rearrange (σ : Equiv.Perm (Fin d)) (v : Vec d) (i : Fin d) (k : ℕ) :
    raise v (σ i) k ∘ σ = raise (v ∘ σ) i k := by
  funext j
  simp [raise]

theorem permute (σ τ : Equiv.Perm (Fin d)) (μ : List ℕ) (f : Degrees d → ℚ) :
    distribute μ (fun s => f (s.1 ∘ σ, s.2 ∘ τ)) = distribute μ f := by
  induction μ generalizing f with
  | nil => rfl
  | cons k μ ih =>
    rw [distribute]
    refine Eq.trans ?_ (ih (cycleStep k f))
    apply congrArg (distribute μ)
    funext s
    rw [cycleStep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · rw [← Equiv.sum_comp σ (fun i => f (raise s.1 i k ∘ σ, s.2 ∘ τ))]
      simp only [rearrange]
    · rw [← Equiv.sum_comp τ (fun i => (-1 : ℚ)^(k-1) * f (s.1 ∘ σ, raise s.2 i k ∘ τ))]
      simp only [rearrange]

private theorem fix_swap {a : Vec d} {i j : Fin d} (eq : a i = a j) (l : Fin d) :
    a (Equiv.swap i j l) = a l := by
  by_cases h : l = i
  · subst l; simp [eq]
  by_cases t : l = j
  · subst l; simp [eq]
  rw [Equiv.swap_apply_of_ne_of_ne h t]

private theorem vanishes (F : Forest h) (a b : Vec d) (σ τ : Equiv.Perm (Fin d))
    (e : ∀ s : Degrees d, minor a b (s.1 ∘ σ,s.2 ∘ τ) = -1 * minor a b s) :
    spectrum F d a b = 0 := by
  unfold spectrum
  rw [← R_zero F]
  apply R_congr
  intro μ _
  have u := permute σ τ μ (minor a b)
  rw [funext e, dist_mul] at u
  unfold χ
  linarith

theorem repeat_left (F : Forest h) (a b : Vec d) {i j : Fin d} (ne : i ≠ j) (eq : a i = a j) :
    spectrum F d a b = 0 := by
  apply vanishes F a b (Equiv.swap i j) (Equiv.refl _)
  intro s
  have p := Matrix.det_permute (Equiv.swap i j)
    (Matrix.of fun u v => hook (a u) (b v) (s.1 u) (s.2 v))
  simp only [Equiv.Perm.sign_swap ne, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one] at p
  rw [minor, minor, ← p]
  apply congrArg Matrix.det
  ext u v
  simp [fix_swap eq]

theorem repeat_right (F : Forest h) (a b : Vec d) {i j : Fin d} (ne : i ≠ j) (eq : b i = b j) :
    spectrum F d a b = 0 := by
  apply vanishes F a b (Equiv.refl _) (Equiv.swap i j)
  intro s
  have p := Matrix.det_permute' (Equiv.swap i j)
    (Matrix.of fun u v => hook (a u) (b v) (s.1 u) (s.2 v))
  simp only [Equiv.Perm.sign_swap ne, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one] at p
  rw [minor, minor, ← p]
  apply congrArg Matrix.det
  ext u v
  simp [fix_swap eq]

/-- Lowering one coordinate by one preserves strict order or causes a collision. -/
theorem lower_or_repeat (a : Vec d) (ha : StrictAnti a) (i : Fin d) :
    StrictAnti (lower a i 1) ∨ ∃ j, i ≠ j ∧ lower a i 1 i = lower a i 1 j := by
  by_cases h : ∃ j, i ≠ j ∧ lower a i 1 i = lower a i 1 j
  · exact Or.inr h
  refine Or.inl ?_
  intro u v huv
  have g := ha huv
  by_cases u' : u = i
  · subst u
    have z : lower a i 1 i ≠ lower a i 1 v := fun e => h ⟨v,ne_of_lt huv,e⟩
    simp only [lower, Function.update_self, Function.update_of_ne (ne_of_gt huv)] at z ⊢
    omega
  · by_cases v' : v = i
    · subst v
      simp only [lower, Function.update_self, Function.update_of_ne u']
      omega
    · simpa only [lower, Function.update_of_ne u', Function.update_of_ne v'] using g

end Bonsai.Moves
