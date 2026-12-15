module

public import Record.Schur.Unique
public import Record.Schur.ForestOrder
public import Record.Schur.Signs

@[expose] public section

/-! Public interface without any recursive definition of a label distribution,
without character tables, and without defining Schur positivity by a hidden
predicate on unordered forests. -/
noncomputable section
namespace Bonsai.JT
open MvPolynomial Finset Literal
variable {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop} {h : ℕ} {F : Forest h}

/-- The literal commutative record polynomial. -/
def fromLabels (a : V → V → Prop) : Sym :=
  C (((Fintype.card V).factorial:ℚ)⁻¹) * ∑ L : Equiv.Perm V, powerWord (edgeWord a univ L)

/-- Literal definition: a nonnegative linear combination of ordinary
Jacobi–Trudi determinants of partitions of the actual number of vertices. -/
def Positive (a : V → V → Prop) : Prop :=
  ∃ f : List ℕ → ℚ, (∀ l, PartitionOf (Fintype.card V) l → 0 ≤ f l) ∧
    fromLabels a = ∑ l ∈ diagrams (Fintype.card V), C (f l)*schurPoly l

theorem labels_eq (M : Realizes a univ F) : fromLabels a = record F := by
  have c : Fintype.card V = size F := by simpa using M.card
  rw [fromLabels,c,record_literal M]

theorem literal_iff (M : Realizes a univ F) : Positive a ↔ SchurPositive F := by
  have c : Fintype.card V = size F := by simpa using M.card
  rw [Positive,labels_eq M,c]
  constructor
  · rintro ⟨f,hf,e⟩ l p
    rw [record_unique F f e p]
    exact hf l p
  · exact fun ok => ⟨schur F,ok,record_expansion F⟩

theorem all_vertex_orders (o : Realizes.OrderSpec a univ) :
    ∃ F : Forest (Fintype.card V), Realizes a univ F ∧ (Positive a ↔ SchurPositive F) := by
  obtain ⟨F,M,_⟩ := from_vertex_order o
  exact ⟨F,M,literal_iff M⟩

theorem all_multisets (F : Forest h) :
    ∃ a : Fin (size F) → Fin (size F) → Prop, Realizes a univ F ∧
      Realizes.OrderSpec a univ ∧ (Positive a ↔ SchurPositive F) := by
  obtain ⟨a,M,_⟩ := literal_edge_law F
  exact ⟨a,M,M.orderSpec,literal_iff M⟩

theorem literal_branch_star {G : Forest (h+1)} (M : Realizes a univ (root G))
    (ev : Even (Fintype.card V)) (branch : 2 ≤ G.card) (ok : Positive a) : G = G.card • leaf h := by
  have c : Fintype.card V = size (root G) := by simpa using M.card
  exact Harmonic.even_rigidity G (c ▸ ev) branch ((literal_iff M).mp ok)

theorem literal_binary_bad {A B : Forest h} {t : ℕ}
    (M : Realizes a univ (plant (t+1) (root A+root B)))
    (odd : Odd (size (root A+root B))) : ¬ Positive a :=
  fun p => (Harmonic.binary_obstruction t A B odd).2 ((literal_iff M).mp p)
end Bonsai.JT
