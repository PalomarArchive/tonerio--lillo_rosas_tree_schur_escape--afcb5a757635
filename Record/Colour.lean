module

public import Record.Digits

/-!
Signed colourings make the coefficient-extraction argument independent of
the representation used to evaluate the pruning polynomial.
-/

@[expose] public section
noncomputable section
namespace Bonsai
open Multiset
variable {h d : ℕ}

/-- Integral power-sum evaluation with the `n!` normalization. -/
def value (F : Forest h) (p : ℕ → ℕ) : ℕ :=
  ((words (size F) F).map fun μ => (μ.map p).prod).sum

theorem value_one (F : Forest h) : value F (fun _ => 1) = (size F).factorial := by
  have h1 : ∀ μ : List ℕ, (μ.map (fun _ => (1 : ℕ))).prod = 1 := by
    intro μ
    induction μ <;> simp_all
  simp only [value, h1, map_const', sum_replicate, (words_spec F).1, smul_eq_mul, mul_one]

theorem value_eval (F : Forest h) (p : ℕ → ℕ) :
    (value F p : ℚ) = (size F).factorial * powerSum F (fun i => (p i : ℚ)) := by
  unfold powerSum R value
  rw [← scale_words, Nat.cast_multiset_sum, map_map]
  simp only [Function.comp_def, Nat.cast_list_prod, List.map_map]

abbrev Mark (d : ℕ) := Degrees d × ℤ

def degree (v : Degrees d) := (∑ i, v.1 i) + ∑ i, v.2 i

def addCycle (k : ℕ) (m : Mark d) : Multiset (Mark d) :=
  (Finset.univ : Finset (Fin d)).val.bind fun i =>
    {((raise m.1.1 i k, m.1.2), m.2),
     ((m.1.1, raise m.1.2 i k), (-1 : ℤ)^(k-1) * m.2)}

def colours (d : ℕ) : List ℕ → Multiset (Mark d)
  | [] => {((0,0),1)}
  | k :: μ => (colours d μ).bind (addCycle k)

def marks (d : ℕ) (F : Forest h) := (words (size F) F).bind (colours d)

theorem colours_eval (μ : List ℕ) (f : Degrees d → ℚ) :
    ((colours d μ).map fun m => (m.2 : ℚ) * f m.1).sum = distribute μ f := by
  induction μ generalizing f with
  | nil => simp [colours, distribute]
  | cons k μ ih =>
    rw [colours, map_bind, sum_bind, distribute, ← ih]
    apply congrArg Multiset.sum
    apply map_congr rfl
    intro m _
    rw [addCycle, map_bind, sum_bind, Finset.mul_sum]
    change _ = (Finset.univ.val.map _).sum
    apply congrArg Multiset.sum
    apply map_congr rfl
    intro i _
    simp only [insert_eq_cons, map_cons, map_singleton, sum_cons, sum_singleton, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    ring

theorem colours_card (μ : List ℕ) : (colours d μ).card = (2*d)^μ.length := by
  induction μ with
  | nil => simp [colours]
  | cons k μ ih =>
    have aux (m : Mark d) : (addCycle k m).card = 2*d := by
      simp [addCycle, two_mul]
    rw [colours, card_bind]
    simp only [Function.comp_def, aux, map_const', sum_replicate, ih, smul_eq_mul,
      List.length_cons, pow_succ]

theorem colours_spec (μ : List ℕ) (m : Mark d) (hm : m ∈ colours d μ) :
    degree m.1 = μ.sum ∧ |m.2| ≤ 1 := by
  induction μ generalizing m with
  | nil =>
    simp only [colours, mem_singleton] at hm
    simp [hm, degree]
  | cons k μ ih =>
    rw [colours] at hm
    obtain ⟨s, hs, hm⟩ := mem_bind.mp hm
    obtain ⟨e, b⟩ := ih s hs
    rw [addCycle] at hm
    obtain ⟨i, _, hm⟩ := mem_bind.mp hm
    simp only [insert_eq_cons, mem_cons, mem_singleton] at hm
    have inc (v : Fin d → ℕ) : (∑ j, raise v i k j) = (∑ j, v j) + k := by
      simp [raise, Finset.sum_add_distrib]
    unfold degree at e
    rcases hm with rfl | rfl
    · simp only [degree, inc, List.sum_cons]
      exact ⟨by omega, b⟩
    · simp only [degree, inc, List.sum_cons, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact ⟨by omega, b⟩

theorem marks_spec (F : Forest h) (m : Mark d) (hm : m ∈ marks d F) :
    degree m.1 = size F ∧ |m.2| ≤ 1 := by
  obtain ⟨μ, hμ, hm⟩ := mem_bind.mp hm
  exact ⟨(colours_spec μ m hm).1.trans ((words_spec F).2 μ hμ).1, (colours_spec μ m hm).2⟩

theorem marks_bound (F : Forest h) (hd : 0 < d) :
    (marks d F).card ≤ (size F).factorial * (2*d)^(size F) := by
  rw [marks, card_bind]
  trans ((words (size F) F).map fun _ => (2*d)^(size F)).sum
  · apply sum_map_le_sum_map
    intro μ hμ
    rw [Function.comp_apply, colours_card]
    exact Nat.pow_le_pow_right (by omega) ((words_spec F).2 μ hμ).2.1
  · rw [map_const', sum_replicate, (words_spec F).1, smul_eq_mul]

def total (F : Forest h) (f : Degrees d → ℚ) : ℚ :=
  ((marks d F).map fun m => (m.2 : ℚ) * f m.1).sum

theorem total_law (F : Forest h) (f : Degrees d → ℚ) :
    total F f = (size F).factorial * R F (fun μ => distribute μ f) := by
  simp only [total, marks, map_bind, sum_bind, colours_eval, scale_words, R]

/-- Linearize the high-dimensional Giambelli test by integral monomial weights. -/
def dot (w v : Fin d → ℕ) : ℕ := ∑ i, w i * v i

def code (w v : Degrees d) : ℕ := dot w.1 v.1 + dot w.2 v.2

theorem dot_raise (w v : Fin d → ℕ) (i : Fin d) (k : ℕ) :
    dot w (raise v i k) = dot w v + w i * k := by
  simp [dot, raise, mul_add, Finset.sum_add_distrib, mul_ite]

def Point (w : Degrees d) (B : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → (p k : ℚ) =
    ∑ i, ((B : ℚ)^(w.1 i * k) + (-1 : ℚ)^(k-1) * (B : ℚ)^(w.2 i * k))

theorem distribute_point {w : Degrees d} {B : ℕ} {p : ℕ → ℕ} (ev : Point w B p)
    (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) (a : ℚ) :
    distribute μ (fun v => a * (B : ℚ)^(code w v)) = a * ((μ.map p).prod : ℕ) := by
  induction μ generalizing a with
  | nil => simp [distribute, code, dot]
  | cons k μ ih =>
    have hk := hμ k List.mem_cons_self
    have hm : ∀ j ∈ μ, 0 < j := fun j hj => hμ j (List.mem_cons_of_mem _ hj)
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, ← mul_assoc, ← ih hm, distribute]
    apply congrArg (distribute μ)
    funext v
    rw [ev k hk, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [code, dot_raise, pow_add]
    ring

theorem pack_value {w : Degrees d} {B : ℕ} {p : ℕ → ℕ} (ev : Point w B p)
    (F : Forest h) : (value F p : ℤ) = Digits.pack (fun m => code w m.1) Prod.snd B (marks d F) := by
  suffices (value F p : ℚ) = total F (fun v => (B:ℚ)^(code w v)) by
    unfold total at this
    apply Int.cast_injective (α := ℚ)
    simpa only [Digits.pack, Int.cast_multiset_sum, Int.cast_natCast, map_map, Function.comp_def,
      Int.cast_mul, Int.cast_pow] using this
  rw [total_law, R, ← scale_words, value, Nat.cast_multiset_sum, map_map]
  apply congrArg Multiset.sum
  apply map_congr rfl
  intro μ hμ
  simpa only [Function.comp_apply, one_mul] using (distribute_point ev μ ((words_spec F).2 μ hμ).2.2 1).symm

end Bonsai
