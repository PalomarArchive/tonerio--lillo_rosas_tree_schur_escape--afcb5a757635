module

public import Record.Schur.Realize

@[expose] public section

/-! Uniform bijections and strict-ancestor records, including full Foata order.
In the induction the ambient permutation stays fixed. The subset left after
conditioning on a maximum still has exchangeable weights under internal swaps.
This avoids *assuming* the uniformity of the standardized surviving labels. -/
noncomputable section
open Finset Equiv
open scoped Classical
namespace Bonsai.Literal
variable {V : Type} [LinearOrder V] {h : ℕ} {a : V → V → Prop}
  {S T : Finset V} {F : Forest h} {L : Perm V} {u v : V}

def Record (a : V → V → Prop) (S : Finset V) (L : Perm V) (v : V) : Prop :=
  ∀ x ∈ S, a x v → x ≠ v → L x < L v

def records (a : V → V → Prop) (S : Finset V) (L : Perm V) := S.filter (Record a S L)

def Wins (a : V → V → Prop) (S : Finset V) (L : Perm V) (v u : V) : Prop :=
  a v u ∧ ∀ x ∈ S, a x u → L x ≤ L v

def block (a : V → V → Prop) (S : Finset V) (L : Perm V) (v : V) := S.filter (Wins a S L v)

/-- Read the cardinalities of the record blocks in decreasing order of record labels. -/
def word (a : V → V → Prop) (S : Finset V) (L : Perm V) : List ℕ :=
  (((records a S L).image L).sort (· ≥ ·)).map fun i => (block a S L (L.symm i)).card

def Peak (S : Finset V) (L : Perm V) (v : V) : Prop := ∀ x ∈ S, L x ≤ L v

theorem wins_unique {w : V} (hv : v ∈ S) (hw : w ∈ S) (p : Wins a S L v u)
    (q : Wins a S L w u) : v = w :=
  L.injective (le_antisymm (q.2 v hv p.1) (p.2 w hw q.1))

theorem wins_record (M : Realizes a S F) (hv : v ∈ S) (hu : u ∈ S)
    (p : Wins a S L v u) : Record a S L v := by
  intro x hx hxv hne
  exact lt_of_le_of_ne (p.2 _ hx (M.orderSpec.trans _ hx _ hv _ hu hxv p.1))
    (fun e => hne (L.injective e))

theorem wins_exists (M : Realizes a S F) (L : Perm V) (hu : u ∈ S) :
    ∃ v ∈ S, Wins a S L v u := by
  obtain ⟨v,hv,mx⟩ := exists_max_image (S.filter fun x => a x u) L
    ⟨u, mem_filter.mpr ⟨hu, M.orderSpec.refl u hu⟩⟩
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,
    fun x hx h => mx x (mem_filter.mpr ⟨hx,h⟩)⟩

theorem record_wins (M : Realizes a S F) (hv : v ∈ S) (p : Record a S L v) :
    Wins a S L v v := by
  refine ⟨M.orderSpec.refl _ hv, ?_⟩
  intro x hx h
  by_cases he : x = v
  · exact he ▸ le_rfl
  · exact (p x hx h he).le

theorem peak_record (p : Peak S L v) : Record a S L v := fun x hx _ hn =>
  lt_of_le_of_ne (p x hx) (fun e => hn (L.injective e))

theorem peak_block (p : Peak S L v) : block a S L v = down a S v := by
  apply filter_congr
  exact fun _ _ => ⟨fun q => q.1, fun h => ⟨h, fun x hx _ => p x hx⟩⟩

theorem outside (M : Realizes a S F) (hv : v ∈ S) (hu : u ∈ rest a S v)
    {x : V} (hx : x ∈ S) (hxu : a x u) : x ∈ rest a S v := by
  obtain ⟨hu,hn⟩ := mem_rest.mp hu
  exact mem_rest.mpr ⟨hx,fun h => hn (M.orderSpec.trans _ hv _ hx _ hu h hxu)⟩

theorem records_peak (M : Realizes a S F) (hv : v ∈ S) (p : Peak S L v) :
    records a S L = insert v (records a (rest a S v) L) := by
  ext w
  simp only [records, mem_filter, mem_insert]
  constructor
  · rintro ⟨hw,r⟩
    by_cases e : w = v
    · exact .inl e
    refine .inr ⟨mem_rest.mpr ⟨hw,fun avw => (p w hw).not_gt (r v hv avw (Ne.symm e))⟩, ?_⟩
    exact fun x hx => r x (mem_rest.mp hx).1
  · rintro (rfl|⟨hw,r⟩)
    · exact ⟨hv,peak_record p⟩
    · exact ⟨(mem_rest.mp hw).1,fun x hx h => r x (outside M hv hw hx h) h⟩

theorem block_outside (M : Realizes a S F) (hv : v ∈ S) (p : Peak S L v)
    (hu : u ∈ rest a S v) : block a S L u = block a (rest a S v) L u := by
  ext w
  simp only [block, mem_filter]
  constructor
  · rintro ⟨hw,h,q⟩
    have hn : ¬a v w := by
      intro hvw
      have he := L.injective (le_antisymm (q v hv hvw) (p u (mem_rest.mp hu).1))
      exact (mem_rest.mp hu).2 (he ▸ M.orderSpec.refl v hv)
    exact ⟨mem_rest.mpr ⟨hw,hn⟩,h,fun x hx => q x (mem_rest.mp hx).1⟩
  · rintro ⟨hw,h,q⟩
    exact ⟨(mem_rest.mp hw).1,h,fun x hx h' => q _ (outside M hv hw hx h') h'⟩

theorem word_peak (M : Realizes a S F) (hv : v ∈ S) (p : Peak S L v) :
    word a S L = (down a S v).card :: word a (rest a S v) L := by
  have le : ∀ j ∈ (records a (rest a S v) L).image L, L v ≥ j := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    exact p w (mem_rest.mp (mem_filter.mp hw).1).1
  have no : L v ∉ (records a (rest a S v) L).image L := by
    intro hj
    obtain ⟨w,hw,he⟩ := mem_image.mp hj
    obtain rfl := L.injective he
    exact (mem_rest.mp (mem_filter.mp hw).1).2 (M.orderSpec.refl _ hv)
  unfold word
  rw [records_peak M hv p, image_insert, sort_insert (· ≥ ·) le no,
    List.map_cons, L.symm_apply_apply, peak_block p]
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ((mem_sort _).mp hj)
  rw [L.symm_apply_apply, block_outside M hv p (mem_filter.mp hw).1]

/-- Arbitrary unnormalized exchangeable weights are useful here, even signed ones. -/
def Exchangeable (S : Finset V) (w : Perm V → ℚ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ σ, w (σ * swap x y) = w σ

def restrictPeak (S : Finset V) (w : Perm V → ℚ) (v : V) (σ : Perm V) : ℚ :=
  if Peak S σ v then w σ else 0

variable {w : Perm V → ℚ} {x y : V}

theorem swap_peak (hx : x ∈ S) (hy : y ∈ S) (σ : Perm V) (z : V) :
    Peak S (σ * swap x y) z ↔ Peak S σ (swap x y z) := by
  have h : ∀ u ∈ S, swap x y u ∈ S := by
    intro u hu
    rw [swap_apply_def]
    split_ifs <;> assumption
  constructor
  · intro p u hu
    have invol : swap x y (swap x y u) = u := (swap x y).symm_apply_apply u
    simpa only [Perm.mul_apply, invol] using p (swap x y u) (h u hu)
  · exact fun p u hu => p _ (h u hu)

theorem exchange_rest (M : Realizes a S F) (hw : Exchangeable S w) (hv : v ∈ S) :
    Exchangeable (rest a S v) (restrictPeak S w v) := by
  intro x hx y hy σ
  obtain ⟨hx,hx'⟩ := mem_rest.mp hx
  obtain ⟨hy,hy'⟩ := mem_rest.mp hy
  have nx : v ≠ x := by rintro rfl; exact hx' (M.orderSpec.refl _ hv)
  have ny : v ≠ y := by rintro rfl; exact hy' (M.orderSpec.refl _ hv)
  simp only [restrictPeak, swap_peak hx hy, swap_apply_of_ne_of_ne nx ny, hw x hx y hy]

variable [Fintype V]

theorem mass_swap (hw : Exchangeable S w) (hx : x ∈ S) (hy : y ∈ S) :
    ∑ σ, restrictPeak S w x σ = ∑ σ, restrictPeak S w y σ := by
  apply Fintype.sum_equiv (Equiv.mulRight (swap x y))
  intro σ
  change restrictPeak S w x σ = restrictPeak S w y (σ * swap x y)
  simp only [restrictPeak, swap_peak hx hy, swap_apply_right, hw x hx y hy]

theorem split_peak (hs : S.Nonempty) (w : Perm V → ℚ) (q : Perm V → ℚ) :
    ∑ σ, w σ * q σ = ∑ v ∈ S, ∑ σ, restrictPeak S w v σ * q σ := by
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro σ _
  obtain ⟨v,hv,p⟩ := exists_max_image S σ hs
  rw [sum_eq_single_of_mem v hv]
  · simp [restrictPeak, show Peak S σ v from p]
  · intro x hx hne
    have np : ¬Peak S σ x := fun t => hne (σ.injective (le_antisymm (p x hx) (t v hv)))
    simp [restrictPeak, np]

theorem mass_peak (hw : Exchangeable S w) (hv : v ∈ S) :
    (S.card : ℚ) * (∑ σ, restrictPeak S w v σ) = ∑ σ, w σ := by
  have e := split_peak (show S.Nonempty from ⟨v,hv⟩) w (fun _ => 1)
  simp only [mul_one] at e
  rw [e, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => mass_swap hw hv hx

/-- Strong form: condition on *any* ambient distribution invariant under swaps
of vertices in S. Valid for every test of the ordered word, not only products. -/
theorem weighted (M : Realizes a S F) (hw : Exchangeable S w) (f : List ℕ → ℚ) :
    ∑ σ, w σ * f (word a S σ) = (∑ σ, w σ) * R F f := by
  induction n : size F using Nat.strong_induction_on generalizing S F w f with
  | ind n ih =>
    have c := M.card
    by_cases nz : S.Nonempty
    · have pos : 0 < S.card := card_pos.mpr nz
      have pos' : (S.card : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ pos'
      rw [split_peak nz, Finset.mul_sum]
      conv => rhs; rw [mul_left_comm, c, prune F (by omega), ← Multiset.sum_map_mul_left]
      apply M.sum_cuts
      intro v hv G N
      have he : (rest a S v).card < S.card := by
        have e := card_filter_add_card_filter_not (s := S) (a v)
        have d : 0 < (S.filter (a v)).card :=
          card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,M.orderSpec.refl v hv⟩⟩
        unfold rest
        omega
      have step := ih (size G) (by rw [← N.card]; omega) N (exchange_rest M hw hv)
        (fun μ => f ((down a S v).card :: μ)) rfl
      have eq : ∑ σ, restrictPeak S w v σ * f (word a S σ) =
          ∑ σ, restrictPeak S w v σ * f ((down a S v).card :: word a (rest a S v) σ) := by
        apply sum_congr rfl
        intro σ _
        by_cases p : Peak S σ v
        · rw [word_peak M hv p]
        · simp [restrictPeak,p]
      rw [eq,step,← mul_assoc,mass_peak hw hv]
    · have eq : S = ∅ := not_nonempty_iff_eq_empty.mp nz
      subst S
      have hz : size F = 0 := by simpa using c.symm
      simp [word, records, R, hz, law, Finset.sum_mul]

/-- Literal Lillo–Rosas labeling sum on any finite ordered vertex realization. -/
theorem permutation_sum (M : Realizes a univ F) (f : List ℕ → ℚ) :
    ∑ σ : Perm V, f (word a univ σ) = (size F).factorial * R F f := by
  have eq : Fintype.card V = size F := by simpa using M.card
  simpa [Fintype.card_perm, eq] using weighted M (w := fun _ => 1) (by intro; simp) f

/-- Every shipped forest possesses a bona fide vertex set [n] and one fixed
ancestor relation giving the entire pruning law for all tests simultaneously. -/
theorem literal_law (F : Forest h) :
    ∃ a : Fin (size F) → Fin (size F) → Prop, Realizes a univ F ∧
      ∀ f : List ℕ → ℚ, R F f =
        (∑ σ : Perm (Fin (size F)), f (word a univ σ)) / (size F).factorial := by
  obtain ⟨a,M⟩ := Realizes.exists_on F (univ : Finset (Fin (size F))) (by simp)
  refine ⟨a,M,fun f => ?_⟩
  rw [permutation_sum M]
  have p : (0 : ℚ) < (size F).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp
end Bonsai.Literal
