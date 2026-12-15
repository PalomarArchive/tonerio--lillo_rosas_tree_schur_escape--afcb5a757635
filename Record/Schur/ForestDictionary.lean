module

public import Record.Schur.Narrow

@[expose] public section

/-! Vertex realizations and persistent Schur obstructions. -/
namespace Bonsai
open JT Literal Harmonic HookProduct Alphabet

/-- Literal bijections, not just the existential integer inventory. -/
theorem realization_dictionary {h : ℕ} (F : Forest h) :
    ∃ a : Fin (size F) → Fin (size F) → Prop,
      Realizes a Finset.univ F ∧ Realizes.OrderSpec a Finset.univ ∧
      (∀ f : List ℕ → ℚ, R F f =
        (∑ L : Equiv.Perm (Fin (size F)), f (edgeWord a Finset.univ L)) / (size F).factorial) ∧
      (fromLabels a = ∑ l ∈ diagrams (size F), MvPolynomial.C (schur F l)*schurPoly l) ∧
      (∀ c : List ℕ → ℚ, fromLabels a = ∑ l ∈ diagrams (size F), MvPolynomial.C (c l)*schurPoly l →
        ∀ l, PartitionOf (size F) l → c l = schur F l) ∧
      (Positive a ↔ SchurPositive F) := by
  obtain ⟨a,M,e⟩ := literal_edge_law F
  refine ⟨a,M,M.orderSpec,e,(labels_eq M).trans (record_expansion F),?_,literal_iff M⟩
  intro c ec l pl
  exact (record_unique F c ((labels_eq M).symm.trans ec) pl).symm

/-- All heights, arbitrary addends, and no condition on their signs. -/
theorem permanent_realization (l k : ℕ) (hl : 0 < l) (G : Forest (6+k))
    {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop}
    (M : Realizes a Finset.univ (widen (Family.branch l 2 4) k+G)) :
    ¬Positive a := fun ok => Four.infinite_blockers l k hl G ((literal_iff M).mp ok)

/-- Every isolated padding still escapes; a failing partition of Durfee at
least three exists at *every* one of these orders. -/
theorem padded_gap (r : ℕ) :
    size (pad T25 r) = 25+r ∧
    (∀ l, PartitionOf (25+r) l → row l 2 ≤ 2 → 12517/10094700 ≤ schur (pad T25 r) l) ∧
    (∃ l, PartitionOf (25+r) l ∧ 3 ≤ row l 2 ∧ schur (pad T25 r) l < 0) ∧
    (∀ G : Forest 6, ¬SchurPositive (pad T25 r+G)) := by
  have sz : size (pad T25 r) = 25+r := by rw [pad,size_add,Results.order25,size_smul,size_leaf,mul_one]
  obtain ⟨ok,bad⟩ := permanent_escape r
  unfold Window at ok
  rw [sz] at ok
  refine ⟨sz,ok,?_,bad⟩
  have b := bad 0
  rw [add_zero,SchurPositive,sz] at b
  push Not at b
  obtain ⟨l,p,h⟩ := b
  refine ⟨l,p,?_,h⟩
  by_contra! le
  have := ok l p (by omega)
  linarith

/-- Beyond an existential threshold L₀, every realization fails positivity. -/
theorem balanced_realization (d : ℕ) (hd : 3 ≤ d) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ k : ℕ, ∀ G : Forest (d+3+k),
      ∀ {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop},
      Realizes a Finset.univ (widen (root (L • leaf (d+1) + Balanced.Ctree d)) k + G) → ¬Positive a := by
  obtain ⟨L₀,h⟩ := Balanced.balanced_unmaskable d hd
  exact ⟨L₀,fun L hL k G _ _ _ _ M p => h L hL k G ((literal_iff M).mp p)⟩
end Bonsai
