module

public import Record.Pruning
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Finite vertex realizations of *the actual* unordered forest type in Record.
The relation `a x y` means x is a weak ancestor of y. A constructor makes a new
minimum or takes a separated union. No labeling counts are assumed. -/
noncomputable section
open Finset
open scoped Classical
namespace Bonsai.Literal
variable {V : Type} [DecidableEq V] {h : ℕ} {a b : V → V → Prop}
  {S T : Finset V} {F : Forest h}

inductive Realizes (a : V → V → Prop) : {h : ℕ} → Finset V → Forest h → Prop where
  | empty {h : ℕ} : Realizes a ∅ (0 : Forest h)
  | graft {h : ℕ} {S : Finset V} {F : Forest h} (r : V) (hr : r ∉ S)
      (ar : a r r) (ha : ∀ x ∈ S, a r x ∧ ¬a x r) (sub : Realizes a S F) :
      Realizes a (insert r S) (root F)
  | join {h : ℕ} {S T : Finset V} {F G : Forest h} (dis : Disjoint S T)
      (sep : ∀ x ∈ S, ∀ y ∈ T, ¬a x y ∧ ¬a y x)
      (l : Realizes a S F) (r : Realizes a T G) : Realizes a (S ∪ T) (F+G)

namespace Realizes

theorem card (M : Realizes a S F) : S.card = size F := by
  induction M with
  | empty => simp
  | graft r hr _ _ _ ih => simp [hr, ih]
  | join dis _ _ _ il ir => rw [card_union_of_disjoint dis, size_add, il, ir]

theorem changeRel (M : Realizes a S F) (e : ∀ x ∈ S, ∀ y ∈ S, a x y ↔ b x y) :
    Realizes b S F := by
  induction M with
  | empty => exact .empty
  | graft r hr ar ha _ ih =>
    simp only [mem_insert] at e
    apply graft r hr ((e r (.inl rfl) r (.inl rfl)).mp ar)
    · intro x hx
      rw [← e r (.inl rfl) x (.inr hx), ← e x (.inr hx) r (.inl rfl)]
      exact ha x hx
    · exact ih (fun x hx y hy => e x (.inr hx) y (.inr hy))
  | join dis sep _ _ il ir =>
    simp only [mem_union] at e
    apply join dis
    · intro x hx y hy
      rw [← e x (.inl hx) y (.inr hy), ← e y (.inr hy) x (.inl hx)]
      exact sep x hx y hy
    · exact il (fun x hx y hy => e x (.inl hx) y (.inl hy))
    · exact ir (fun x hx y hy => e x (.inr hx) y (.inr hy))

theorem exists_root (F : Forest h) (e : S.card = size (root F))
    (sub : ∀ T : Finset V, T.card = size F → ∃ a, Realizes a T F) :
    ∃ a, Realizes a S (root F) := by
  rw [size_root] at e
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a,M⟩ := sub (S.erase r) (by rw [card_erase_of_mem hr]; omega)
  refine ⟨fun x y => x = r ∨ (y ≠ r ∧ a x y), ?_⟩
  rw [← insert_erase hr]
  apply graft r (notMem_erase _ _) (.inl rfl)
  · intro x hx
    simp [(mem_erase.mp hx).1]
  · apply M.changeRel
    intro x hx y hy
    simp [(mem_erase.mp hx).1, (mem_erase.mp hy).1]

theorem exists_union {G : Forest h} (e : S.card = size (F+G))
    (l : ∀ T : Finset V, T.card = size F → ∃ a, Realizes a T F)
    (r : ∀ T : Finset V, T.card = size G → ∃ a, Realizes a T G) :
    ∃ a, Realizes a S (F+G) := by
  rw [size_add] at e
  obtain ⟨T,ht,et⟩ := exists_subset_card_eq (show size F ≤ S.card by omega)
  obtain ⟨a,M⟩ := l T et
  obtain ⟨b,N⟩ := r (S \ T) (by rw [card_sdiff_of_subset ht]; omega)
  refine ⟨fun x y => (x ∈ T ∧ y ∈ T ∧ a x y) ∨ (x ∉ T ∧ y ∉ T ∧ b x y), ?_⟩
  conv => arg 2; rw [← union_sdiff_of_subset ht]
  apply join disjoint_sdiff
  · intro x hx y hy
    simp [hx, (mem_sdiff.mp hy).2]
  · apply M.changeRel
    intro x hx y hy
    simp [hx, hy]
  · apply N.changeRel
    intro x hx y hy
    simp [(mem_sdiff.mp hx).2, (mem_sdiff.mp hy).2]

/-- Even repeated isomorphic subtrees can be realized on any prescribed set. -/
theorem exists_on (F : Forest h) (S : Finset V) (e : S.card = size F) :
    ∃ a, Realizes a S F := by
  induction h generalizing S with
  | zero =>
    have h0 : F = 0 := Multiset.eq_zero_of_forall_notMem fun x _ => Empty.elim x
    subst F
    rw [size_zero, card_eq_zero] at e
    subst S
    exact ⟨fun _ _ => False, .empty⟩
  | succ h ih =>
    induction F using Multiset.induction_on generalizing S with
    | empty =>
      rw [size_zero, card_eq_zero] at e
      subst S
      exact ⟨fun _ _ => False, .empty⟩
    | cons t A iA =>
      let B : Forest h := t
      rw [← Multiset.singleton_add] at e ⊢
      exact exists_union (F := root B) (G := A) e
        (fun _ he => exists_root B he (ih B)) iA

/-- The elementary order properties needed to identify the components of a cut. -/
structure OrderSpec (a : V → V → Prop) (S : Finset V) : Prop where
  refl : ∀ x ∈ S, a x x
  anti : ∀ x ∈ S, ∀ y ∈ S, a x y → a y x → x = y
  trans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, a x y → a y z → a x z
  chain : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, a x z → a y z → a x y ∨ a y x

theorem orderSpec (M : Realizes a S F) : OrderSpec a S := by
  induction M with
  | empty => constructor <;> simp
  | graft r hr ar ha _ ih =>
    have ⟨rr,an,tr,ch⟩ := ih
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ar
      · exact rr x hx
    · intro x hx0 y hy0
      rcases mem_insert.mp hx0 with rfl | hx <;> rcases mem_insert.mp hy0 with rfl | hy
      · simp
      · exact fun _ h => ((ha _ hy).2 h).elim
      · exact fun h => ((ha _ hx).2 h).elim
      · exact an _ hx _ hy
    · intro x hx0 y hy0 z hz hxy hyz
      rcases mem_insert.mp hx0 with rfl | hx
      · rcases mem_insert.mp hz with rfl | hz
        · exact ar
        · exact (ha _ hz).1
      rcases mem_insert.mp hy0 with rfl | hy
      · exact ((ha _ hx).2 hxy).elim
      rcases mem_insert.mp hz with rfl | hz
      · exact ((ha _ hy).2 hyz).elim
      exact tr _ hx _ hy _ hz hxy hyz
    · intro x hx0 y hy0 z hz hxz hyz
      rcases mem_insert.mp hx0 with rfl | hx <;> rcases mem_insert.mp hy0 with rfl | hy
      · exact .inl ar
      · exact .inl (ha _ hy).1
      · exact .inr (ha _ hx).1
      rcases mem_insert.mp hz with rfl | hz
      · exact ((ha _ hx).2 hxz).elim
      exact ch _ hx _ hy _ hz hxz hyz
  | join dis sep _ _ il ir =>
    constructor
    · intro x hx
      exact (mem_union.mp hx).elim (il.refl _) (ir.refl _)
    · intro x hx y hy hxy hyx
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · exact il.anti _ hx _ hy hxy hyx
      · exact ((sep _ hx _ hy).1 hxy).elim
      · exact ((sep _ hy _ hx).2 hxy).elim
      · exact ir.anti _ hx _ hy hxy hyx
    · intro x hx y hy z hz hxy hyz
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
        rcases mem_union.mp hz with hz|hz
      · exact il.trans _ hx _ hy _ hz hxy hyz
      · exact ((sep _ hy _ hz).1 hyz).elim
      · exact ((sep _ hx _ hy).1 hxy).elim
      · exact ((sep _ hx _ hy).1 hxy).elim
      · exact ((sep _ hy _ hx).2 hxy).elim
      · exact ((sep _ hy _ hx).2 hxy).elim
      · exact ((sep _ hz _ hy).2 hyz).elim
      · exact ir.trans _ hx _ hy _ hz hxy hyz
    · intro x hx y hy z hz hxz hyz
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
        rcases mem_union.mp hz with hz|hz
      · exact il.chain _ hx _ hy _ hz hxz hyz
      · exact ((sep _ hy _ hz).1 hyz).elim
      · exact ((sep _ hz _ hy).2 hyz).elim
      · exact ((sep _ hx _ hz).1 hxz).elim
      · exact ((sep _ hz _ hx).2 hxz).elim
      · exact ((sep _ hy _ hz).1 hyz).elim
      · exact ((sep _ hz _ hy).2 hyz).elim
      · exact ir.chain _ hx _ hy _ hz hxz hyz
end Realizes

def down (a : V → V → Prop) (S : Finset V) (v : V) := S.filter (a v)
def rest (a : V → V → Prop) (S : Finset V) (v : V) := S.filter fun u => ¬a v u

omit [DecidableEq V] in
theorem mem_rest {x v : V} : x ∈ rest a S v ↔ x ∈ S ∧ ¬a v x := mem_filter

theorem cutLeft {v : V} (hv : v ∈ S) (sep : ∀ x ∈ S, ∀ y ∈ T, ¬a x y ∧ ¬a y x) :
    down a (S ∪ T) v = down a S v ∧ rest a (S ∪ T) v = rest a S v ∪ T := by
  have eq : T.filter (a v) = ∅ := filter_eq_empty_iff.mpr fun y hy => (sep v hv y hy).1
  have eq' : T.filter (fun x => ¬a v x) = T := filter_eq_self.mpr fun y hy => (sep v hv y hy).1
  simp only [down, rest, filter_union, eq, eq', union_empty, and_self]

/-- Match the multiset of pruning choices against actual vertices, preserving
multiplicity, descendant-set size and the induced ancestor relation outside. -/
theorem Realizes.sum_cuts (M : Realizes a S F) (g : V → ℚ) (f : ℕ × Forest h → ℚ)
    (agree : ∀ v ∈ S, ∀ G : Forest h, Realizes a (rest a S v) G →
      g v = f ((down a S v).card, G)) :
    ∑ v ∈ S, g v = ((cuts F).map f).sum := by
  induction M generalizing g with
  | empty => simp
  | @graft h S F r hr ar ha sub ih =>
    rw [sum_insert hr, cuts_root, Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
    congr 1
    · have d : down a (insert r S) r = insert r S := by
        apply filter_eq_self.mpr
        intro x hx
        exact (mem_insert.mp hx).elim (by rintro rfl; exact ar) fun h => (ha x h).1
      have e : rest a (insert r S) r = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hx'
        apply hx'
        exact (mem_insert.mp hx).elim (by rintro rfl; exact ar) fun h => (ha x h).1
      simpa only [d, card_insert_of_notMem hr, sub.card] using
        agree r (mem_insert_self _ _) 0 (by rw [e]; exact .empty)
    · apply ih
      intro v hv G N
      have e : rest a (insert r S) v = insert r (rest a S v) := by
        simp [rest, filter_insert, (ha v hv).2]
      have d : down a (insert r S) v = down a S v := by
        simp [down, filter_insert, (ha v hv).2]
      simpa only [d, Function.comp_apply] using
        agree v (mem_insert_of_mem hv) (root G) (by
          rw [e]; exact .graft r (fun h => hr (mem_rest.mp h).1) ar
            (fun x hx => ha x (mem_rest.mp hx).1) N)
  | @join h S T F G dis sep l r il ir =>
    rw [sum_union dis, cuts_add, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_map]
    congr 1
    · apply il
      intro v hv A N
      obtain ⟨d,e⟩ := cutLeft hv sep
      simpa only [d, Function.comp_apply, beside] using
        agree v (mem_union_left _ hv) (A+G) (by
          rw [e]; exact .join (dis.mono_left (filter_subset _ _))
            (fun x hx => sep x (mem_rest.mp hx).1) N r)
    · apply ir
      intro v hv A N
      have sep' : ∀ x ∈ T, ∀ y ∈ S, ¬a x y ∧ ¬a y x := fun x hx y hy => (sep y hy x hx).symm
      obtain ⟨d,e⟩ := cutLeft hv sep'
      specialize agree v (mem_union_right _ hv) (A+F)
      rw [union_comm S T, e, d] at agree
      exact agree (.join (dis.symm.mono_left (filter_subset _ _))
        (fun x hx => sep' x (mem_rest.mp hx).1) N l)
end Bonsai.Literal
