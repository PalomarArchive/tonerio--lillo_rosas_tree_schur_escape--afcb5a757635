module

public import Record.Schur.Labeling

@[expose] public section

/-! The record blocks really are the connected components after removing edges
immediately above strict-ancestor records. `Parent` is the cover relation, not
the transitive closure. The order is recovered from the original edges too. -/
noncomputable section
open Finset Equiv Relation
open scoped Classical
namespace Bonsai.Literal
variable {V : Type} [LinearOrder V] {h : ℕ} {a : V → V → Prop}
  {S : Finset V} {F : Forest h} {L : Perm V} {x y u v : V}

def ancestors (a : V → V → Prop) (S : Finset V) (y : V) := S.filter fun x => a x y

def Parent (a : V → V → Prop) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ a x y ∧ x ≠ y ∧ ∀ z ∈ S, a z y → z ≠ y → a z x

def Keep (a : V → V → Prop) (S : Finset V) (L : Perm V) (x y : V) : Prop :=
  Parent a S x y ∧ ¬Record a S L y

theorem ancestor_lt (M : Realizes a S F) (hx : x ∈ S) (hy : y ∈ S) (hxy : a x y)
    (ne : x ≠ y) : (ancestors a S x).card < (ancestors a S y).card := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,hzx⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,M.orderSpec.trans _ hz _ hx _ hy hzx hxy⟩
  · intro sub
    have mem : y ∈ ancestors a S y := mem_filter.mpr ⟨hy,M.orderSpec.refl _ hy⟩
    exact ne (M.orderSpec.anti _ hx _ hy hxy (mem_filter.mp (sub mem)).2)

theorem parent_unique (M : Realizes a S F) (p : Parent a S x y) (q : Parent a S u y) :
    x = u :=
  M.orderSpec.anti _ p.1 _ q.1 (q.2.2.2.2 _ p.1 p.2.2.1 p.2.2.2.1)
    (p.2.2.2.2 _ q.1 q.2.2.1 q.2.2.2.1)

theorem parent_exists (M : Realizes a S F) (hx : x ∈ S) (hy : y ∈ S) (hxy : a x y)
    (ne : x ≠ y) : ∃ p, Parent a S p y := by
  let D := S.filter fun z => a z y ∧ z ≠ y
  obtain ⟨p,hp,mx⟩ := exists_max_image D (fun z => (ancestors a S z).card)
    ⟨x,mem_filter.mpr ⟨hx,hxy,ne⟩⟩
  obtain ⟨hp,hpy,hne⟩ := mem_filter.mp hp
  refine ⟨p,hp,hy,hpy,hne,?_⟩
  intro z hz hzy hne'
  rcases M.orderSpec.chain _ hz _ hp _ hy hzy hpy with h|h
  · exact h
  by_cases e : p = z
  · subst z; exact M.orderSpec.refl _ hp
  exact ((mx z (mem_filter.mpr ⟨hz,hzy,hne'⟩)).not_gt (ancestor_lt M hp hz h e)).elim

theorem ancestor_iff (M : Realizes a S F) (hx : x ∈ S) (hy : y ∈ S) :
    a x y ↔ ReflTransGen (Parent a S) x y := by
  constructor
  · intro hxy
    induction n : (ancestors a S y).card using Nat.strong_induction_on generalizing y with
    | ind n ih =>
      by_cases e : x = y
      · subst y; exact .refl
      obtain ⟨p,P⟩ := parent_exists M hx hy hxy e
      obtain ⟨hp,_,hpy,hn,h⟩ := P
      have lt := ancestor_lt M hp hy hpy hn
      exact .tail (ih _ (lt.trans_eq n) hp (h _ hx hxy e) rfl)
        ⟨hp,hy,hpy,hn,h⟩
  · intro r
    induction r with
    | refl => exact M.orderSpec.refl _ hx
    | tail _ P ih => exact M.orderSpec.trans _ hx _ P.1 _ P.2.1 (ih P.1) P.2.2.1

theorem keep_iff (M : Realizes a S F) (hv : v ∈ S) (K : Keep a S L x y) :
    Wins a S L v x ↔ Wins a S L v y := by
  obtain ⟨⟨hx,hy,hxy,_,pr⟩,nr⟩ := K
  constructor
  · rintro ⟨hvx,mx⟩
    have e : L y ≤ L v := by
      by_contra! lt
      exact nr fun z hz hzy hne => lt_of_le_of_lt (mx z hz (pr _ hz hzy hne)) lt
    refine ⟨M.orderSpec.trans _ hv _ hx _ hy hvx hxy,?_⟩
    intro z hz hzy
    by_cases h : z = y
    · subst z; exact e
    · exact mx z hz (pr _ hz hzy h)
  · intro w
    have hne : v ≠ y := by
      intro he; subst v; exact nr (wins_record M hv hy w)
    exact ⟨pr _ hv w.1 hne, fun z hz hzx =>
      w.2 z hz (M.orderSpec.trans _ hz _ hx _ hy hzx hxy)⟩

theorem constant_on_component (M : Realizes a S F) (hv : v ∈ S)
    (r : EqvGen (Keep a S L) x y) : Wins a S L v x ↔ Wins a S L v y := by
  induction r with
  | rel _ _ k => exact keep_iff M hv k
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ il ir => exact il.trans ir

theorem reaches_winner (M : Realizes a S F) (hv : v ∈ S) (hy : y ∈ S)
    (w : Wins a S L v y) : EqvGen (Keep a S L) v y := by
  induction n : (ancestors a S y).card using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    by_cases e : v = y
    · subst y; exact .refl _
    obtain ⟨p,P⟩ := parent_exists M hv hy w.1 e
    have K : Keep a S L p y := ⟨P,fun recY => e (wins_unique hv hy w (record_wins M hy recY))⟩
    have lt := ancestor_lt M P.1 hy P.2.2.1 P.2.2.2.1
    exact .trans _ p _ (ih _ (lt.trans_eq n) P.1
      ((keep_iff M hv K).mpr w) rfl) (.rel _ _ K)

/-- Equality of the two partitions, vertex by vertex, without assuming a connected tree. -/
theorem edge_components (M : Realizes a S F) (hx : x ∈ S) (hy : y ∈ S) :
    EqvGen (Keep a S L) x y ↔ ∃ v ∈ records a S L, x ∈ block a S L v ∧ y ∈ block a S L v := by
  constructor
  · intro r
    obtain ⟨v,hv,w⟩ := wins_exists M L hx
    exact ⟨v,mem_filter.mpr ⟨hv,wins_record M hv hx w⟩,mem_filter.mpr ⟨hx,w⟩,
      mem_filter.mpr ⟨hy,(constant_on_component M hv r).mp w⟩⟩
  · rintro ⟨v,hv,bx,by'⟩
    have hv := (mem_filter.mp hv).1
    exact .trans _ v _ (.symm _ _ (reaches_winner M hv hx (mem_filter.mp bx).2))
      (reaches_winner M hv hy (mem_filter.mp by').2)

def labelsInComponent (a : V → V → Prop) (S : Finset V) (L : Perm V) (x : V) :=
  (S.filter (EqvGen (Keep a S L) x)).image L

def edgeWord (a : V → V → Prop) (S : Finset V) (L : Perm V) : List ℕ :=
  (((records a S L).image L).sort (· ≥ ·)).map fun i => (labelsInComponent a S L (L.symm i)).card

theorem component_eq (M : Realizes a S F) (hv : v ∈ records a S L) :
    labelsInComponent a S L v = (block a S L v).image L := by
  obtain ⟨hv,recV⟩ := mem_filter.mp hv
  apply congrArg (Finset.image L)
  apply filter_congr
  intro y hy
  exact ⟨fun r => (constant_on_component M hv r).mp (record_wins M hv recV),reaches_winner M hv hy⟩

theorem largest (M : Realizes a S F) (hv : v ∈ records a S L) :
    L v ∈ labelsInComponent a S L v ∧ ∀ i ∈ labelsInComponent a S L v, i ≤ L v := by
  rw [component_eq M hv]
  obtain ⟨hv,recV⟩ := mem_filter.mp hv
  refine ⟨mem_image_of_mem _ (mem_filter.mpr ⟨hv,record_wins M hv recV⟩),?_⟩
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  obtain ⟨hy,w⟩ := mem_filter.mp hy
  exact w.2 y hy (M.orderSpec.refl _ hy)

theorem edgeWord_eq (M : Realizes a S F) (L : Perm V) : edgeWord a S L = word a S L := by
  apply List.map_congr_left
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_sort _).mp hi)
  rw [L.symm_apply_apply,component_eq M hv,card_image_of_injective _ L.injective]

variable [Fintype V]

theorem edge_expectation (M : Realizes a univ F) (f : List ℕ → ℚ) :
    R F f = (∑ σ : Perm V, f (edgeWord a univ σ)) / (size F).factorial := by
  simp_rw [edgeWord_eq M, permutation_sum M]
  have p : (0 : ℚ) < (size F).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- Same `R`, literal bijective labelings, label sets of edge-cut components,
and tests not assumed to be symmetric. The zero-vertex case is included. -/
theorem literal_edge_law (F : Forest h) :
    ∃ a : Fin (size F) → Fin (size F) → Prop, Realizes a univ F ∧
      ∀ f : List ℕ → ℚ, R F f =
        (∑ σ : Perm (Fin (size F)), f (edgeWord a univ σ)) / (size F).factorial := by
  obtain ⟨a,M,_⟩ := literal_law F
  exact ⟨a,M,edge_expectation M⟩

theorem literal_power (M : Realizes a univ F) (p : ℕ → ℚ) :
    powerSum F p = (∑ σ : Perm V, ((edgeWord a univ σ).map p).prod) / (size F).factorial :=
  edge_expectation M (fun μ => (μ.map p).prod)

theorem literal_schur (M : Realizes a univ F) (shape : List ℕ) :
    schur F shape = (∑ σ : Perm V, character shape (edgeWord a univ σ)) / (size F).factorial :=
  edge_expectation M (character shape)
end Bonsai.Literal
