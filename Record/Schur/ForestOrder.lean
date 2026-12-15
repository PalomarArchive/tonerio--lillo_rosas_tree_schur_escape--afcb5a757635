module

public import Record.Schur.Edges

@[expose] public section

/-! Conversely, any finite partial order in which the ancestors of each vertex
form a chain has a representation by the shipped multiset datatype. This
removes any dependence on first being supplied with an unlabeled shape. -/
noncomputable section
open Finset Equiv
open scoped Classical
namespace Bonsai.Literal
namespace Realizes.OrderSpec
variable {V : Type} [LinearOrder V] {a : V → V → Prop} {S T : Finset V}

omit [LinearOrder V] in
theorem restrict (o : OrderSpec a S) (sub : T ⊆ S) : OrderSpec a T :=
  ⟨fun x hx => o.refl x (sub hx),fun x hx y hy => o.anti x (sub hx) y (sub hy),
    fun x hx y hy z hz => o.trans x (sub hx) y (sub hy) z (sub hz),
    fun x hx y hy z hz => o.chain x (sub hx) y (sub hy) z (sub hz)⟩

omit [LinearOrder V] in
theorem has_root (o : OrderSpec a S) (nz : S.Nonempty) :
    ∃ r ∈ S, ∀ x ∈ S, a x r → x = r := by
  obtain ⟨r,hr,lo⟩ := exists_min_image S (fun x => (ancestors a S x).card) nz
  refine ⟨r,hr,?_⟩
  intro x hx h
  have sub : ancestors a S x ⊆ ancestors a S r := by
    intro y hy
    obtain ⟨hy,hyx⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,o.trans _ hy _ hx _ hr hyx h⟩
  have eq := eq_of_subset_of_card_le sub (lo x hx)
  have ar : r ∈ ancestors a S x := eq.symm ▸ mem_filter.mpr ⟨hr,o.refl _ hr⟩
  exact o.anti _ hx _ hr h (mem_filter.mp ar).2

/-- The height parameter can always be chosen at least the order. -/
theorem realize (o : OrderSpec a S) (h : ℕ) (bd : S.card ≤ h) :
    ∃ F : Forest h, Realizes a S F := by
  induction en : S.card using Nat.strong_induction_on generalizing h S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with e|nz
    · subst S; exact ⟨0,.empty⟩
    have hn := card_pos.mpr nz
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨r,hr,rooted⟩ := o.has_root nz
      let D := down a S r
      let B := rest a S r
      have dr : r ∈ D := mem_filter.mpr ⟨hr,o.refl _ hr⟩
      have ds : D ⊆ S := filter_subset _ _
      have bs : B ⊆ S := filter_subset _ _
      have cd : D.card ≤ S.card := card_le_card ds
      have ed : (D.erase r).card < n := by rw [card_erase_of_mem dr];omega
      have eb : B.card < n := by
        rw [← en]
        exact card_lt_card ⟨bs,fun w => (mem_rest.mp (w hr)).2 (o.refl _ hr)⟩
      obtain ⟨F,mF⟩ := ih _ ed (o.restrict ((erase_subset r D).trans ds)) h (by omega) rfl
      obtain ⟨G,mG⟩ := ih _ eb (o.restrict bs) (h+1) (by omega) rfl
      have mD : Realizes a D (root F) := by
        have HH : ∀ x ∈ D.erase r, a r x ∧ ¬a x r := by
          intro x hx
          obtain ⟨ne,hx⟩ := mem_erase.mp hx
          exact ⟨(mem_filter.mp hx).2,fun e => ne (rooted x (ds hx) e)⟩
        have raw := Realizes.graft r (notMem_erase _ _) (o.refl _ hr) HH mF
        rwa [insert_erase dr] at raw
      have dis : Disjoint D B := by
        apply disjoint_left.mpr
        exact fun _ hd hb => (mem_rest.mp hb).2 (mem_filter.mp hd).2
      have sep : ∀ x ∈ D, ∀ y ∈ B, ¬a x y ∧ ¬a y x := by
        intro x hx y hy
        have ax := (mem_filter.mp hx).2
        have ay := (mem_rest.mp hy).2
        refine ⟨fun t => ay (o.trans _ hr _ (ds hx) _ (bs hy) ax t),?_⟩
        intro t
        rcases o.chain _ (bs hy) _ hr _ (ds hx) t ax with e|e
        · have he := rooted y (bs hy) e
          subst y; exact ay (o.refl _ hr)
        · exact ay e
      have total : D ∪ B = S := by
        ext x
        simp only [mem_union,D,down,mem_filter,B,mem_rest]
        tauto
      exact ⟨root F+G,total ▸ Realizes.join dis sep mD mG⟩
end Realizes.OrderSpec

/-- For any forest order on a prescribed linearly ordered finite vertex set,
there exists a multiset shape whose law agrees with its literal edge cuts. -/
theorem from_vertex_order {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop}
    (o : Realizes.OrderSpec a univ) :
    ∃ F : Forest (Fintype.card V), Realizes a univ F ∧ size F = Fintype.card V ∧
      ∀ f : List ℕ → ℚ, R F f = (∑ L : Perm V, f (edgeWord a univ L)) / (Fintype.card V).factorial := by
  obtain ⟨F,M⟩ := o.realize (Fintype.card V) (by simp)
  have c : size F = Fintype.card V := by simpa using M.card.symm
  exact ⟨F,M,c,fun f => by rw [edge_expectation M,c]⟩
end Bonsai.Literal
