module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace Bonsai

/- Unordered forests, pruning and the Giambelli test. -/
abbrev Tree (h : ℕ) : Type := Nat.rec (motive := fun _ => Type) Empty (fun _ T => Multiset T) h
abbrev Forest (h : ℕ) := Multiset (Tree h)
variable {h d : ℕ}
def liftHeight : {h : ℕ} → Forest h → Forest (h+1)
  | 0, _ => 0 | h+1, F => F.map (fun t => liftHeight (h := h) t)
def root (F : Forest h) : Forest (h+1) := ({F} : Multiset (Forest h))
def size : {h : ℕ} → Forest h → ℕ
  | 0, _ => 0
  | _+1, F => (F.map (fun t => size t + 1)).sum
noncomputable def cuts : {h : ℕ} → Forest h → Multiset (ℕ × Forest h)
  | 0, _ => 0
  | h+1, F => by
    classical
    exact F.bind fun t =>
      let rest := F.erase t
      (size (h := h) t + 1, rest) ::ₘ
        (cuts (h := h) t).map fun q => (q.1, rest + root q.2)
noncomputable def law : ℕ → Forest h → (List ℕ → ℚ) → ℚ
  | 0, _, test => test []
  | n+1, F, test =>
    ((cuts F).map fun q => law (n - (q.1 - 1)) q.2 (fun μ => test (q.1 :: μ))).sum /
      ((n+1 : ℕ) : ℚ)
termination_by n _ _ => n
noncomputable def R (F : Forest h) (test : List ℕ → ℚ) : ℚ := law (size F) F test
noncomputable def powerSum (F : Forest h) (p : ℕ → ℚ) : ℚ := R F (fun μ => (μ.map p).prod)
def PartitionOf (n : ℕ) (l : List ℕ) : Prop := l.sum = n ∧ l.Pairwise (· ≥ ·) ∧ ∀ a ∈ l, 0 < a
def row (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0
def column (l : List ℕ) (i : ℕ) : ℕ := l.countP fun a => i < a
def diagonal : ℕ → List ℕ → ℕ
  | _, [] => 0 | i, a :: l => if i < a then diagonal (i+1) l + 1 else 0
def rank (l : List ℕ) : ℕ := diagonal 0 l
abbrev Degrees (d : ℕ) := (Fin d → ℕ) × (Fin d → ℕ)
def raise (x : Fin d → ℕ) (i : Fin d) (k : ℕ) : Fin d → ℕ := fun j => x j + if j = i then k else 0
def distribute : List ℕ → (Degrees d → ℚ) → ℚ
  | [], f => f (0, 0)
  | k :: μ, f => distribute μ fun s => ∑ i : Fin d,
      (f (raise s.1 i k, s.2) + (-1 : ℚ)^(k-1) * f (s.1, raise s.2 i k))
def hook (a b x y : ℕ) : ℚ := if x ≤ a ∧ y = b + 1 + (a - x) then (-1)^(a - x) else 0
def minor (a b : Fin d → ℕ) (s : Degrees d) : ℚ :=
  Matrix.det (Matrix.of fun i j => hook (a i) (b j) (s.1 i) (s.2 j))
def character (l μ : List ℕ) : ℚ :=
  let a := fun i : Fin (rank l) => row l i - (i.val + 1)
  let b := fun i : Fin (rank l) => column l i - (i.val + 1)
  distribute μ (minor a b)
noncomputable def schur (F : Forest h) (l : List ℕ) : ℚ := R F (character l)
def SchurPositive (F : Forest h) : Prop := ∀ l, PartitionOf (size F) l → 0 ≤ schur F l
def path : (n : ℕ) → Forest n | 0 => 0 | n+1 => root (path n)
def leaf (h : ℕ) : Forest (h+1) := root (0 : Forest h)
def T25 : Forest 6 := root (17 • leaf 4 + root (2 • leaf 3 + path 4))
def outside : List ℕ := List.replicate 4 3 ++ List.replicate 3 2 ++ List.replicate 7 1
def T4 : Forest 6 := root (root (2 • leaf 3))
def plant {h : ℕ} : (m : ℕ) → Forest h → Forest (h+m)
  | 0, F => F | m+1, F => root (plant m F)
def broom (m k : ℕ) : Forest (1+m) := plant m (k • leaf 0)
def obstruction (m k : ℕ) : List ℕ :=
  if Even k then m :: 2 :: List.replicate (k-2) 1 else m :: List.replicate k 1
def pad {h : ℕ} (F : Forest (h+1)) (r : ℕ) := F + r • leaf h
noncomputable section
def words : ℕ → Forest h → Multiset (List ℕ)
  | 0, _ => {[]}
  | n+1, F => (cuts F).bind fun q =>
    let m := n - (q.1 - 1)
    (n.factorial / m.factorial) • (words m q.2).map (q.1 :: ·)
termination_by n _ => n

/- Weak ancestry, records and the components left by cutting their incoming edges. -/
namespace Literal
open Finset Equiv Relation
open scoped Classical
variable {V : Type} [DecidableEq V]
inductive Realizes (a : V → V → Prop) : {h : ℕ} → Finset V → Forest h → Prop where
  | empty {h : ℕ} : Realizes a ∅ (0 : Forest h)
  | graft {h : ℕ} {S : Finset V} {F : Forest h} (r : V) (hr : r ∉ S)
      (ar : a r r) (ha : ∀ x ∈ S, a r x ∧ ¬a x r) (sub : Realizes a S F) :
      Realizes a (insert r S) (root F)
  | join {h : ℕ} {S T : Finset V} {F G : Forest h} (dis : Disjoint S T)
      (sep : ∀ x ∈ S, ∀ y ∈ T, ¬a x y ∧ ¬a y x)
      (l : Realizes a S F) (r : Realizes a T G) : Realizes a (S ∪ T) (F+G)
structure Realizes.OrderSpec (a : V → V → Prop) (S : Finset V) : Prop where
  refl : ∀ x ∈ S, a x x
  anti : ∀ x ∈ S, ∀ y ∈ S, a x y → a y x → x = y
  trans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, a x y → a y z → a x z
  chain : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, a x z → a y z → a x y ∨ a y x
variable {U : Type} [LinearOrder U]
def Record (a : U → U → Prop) (S : Finset U) (L : Perm U) (v : U) : Prop :=
  ∀ x ∈ S, a x v → x ≠ v → L x < L v
def records (a : U → U → Prop) (S : Finset U) (L : Perm U) := S.filter (Record a S L)
def Parent (a : U → U → Prop) (S : Finset U) (x y : U) : Prop :=
  x ∈ S ∧ y ∈ S ∧ a x y ∧ x ≠ y ∧ ∀ z ∈ S, a z y → z ≠ y → a z x
def Keep (a : U → U → Prop) (S : Finset U) (L : Perm U) (x y : U) : Prop := Parent a S x y ∧ ¬Record a S L y
def labelsInComponent (a : U → U → Prop) (S : Finset U) (L : Perm U) (x : U) :=
  (S.filter (EqvGen (Keep a S L) x)).image L
def edgeWord (a : U → U → Prop) (S : Finset U) (L : Perm U) : List ℕ :=
  (((records a S L).image L).sort (· ≥ ·)).map fun i => (labelsInComponent a S L (L.symm i)).card
end Literal

/- Complete generators. E gives the coefficients of the reciprocal generating series. -/
namespace JT
open MvPolynomial Finset Literal
open scoped Classical
abbrev Sym := MvPolynomial ℕ ℚ
def H (n : ℕ) : Sym := if n = 0 then 1 else X n
def part (f : ℕ → Sym) (n x : ℕ) := if x ≤ n then f (n-x) else 0
def E : ℕ → Sym
  | 0 => 1 | n+1 => -∑ i ∈ range (n+1), H (i+1) * E (n-i)
termination_by n => n
def conv (f g : ℕ → Sym) (n : ℕ) := ∑ i ∈ range (n+1), f i * g (n-i)
def rows (l : List ℕ) (N : ℕ) : Matrix (Fin N) (Fin N) Sym := Matrix.of fun i j => part H (row l i+j.val) i
def schurPoly (l : List ℕ) : Sym := (rows l l.length).det
def diagrams (n : ℕ) : Finset (List ℕ) := if h : Set.Finite {l | PartitionOf n l} then h.toFinset else ∅
def power (k : ℕ) : Sym := ∑ j ∈ range k, conv (fun t => part H (t+k) j) E j
def powerWord (μ : List ℕ) : Sym := (μ.map power).prod
def record (F : Forest h) : Sym := C (((size F).factorial:ℚ)⁻¹) * ((words (size F) F).map powerWord).sum
variable {V : Type} [LinearOrder V] [Fintype V]
def fromLabels (a : V → V → Prop) : Sym :=
  C (((Fintype.card V).factorial:ℚ)⁻¹) * ∑ L : Equiv.Perm V, powerWord (edgeWord a univ L)
def Positive (a : V → V → Prop) : Prop :=
  ∃ f : List ℕ → ℚ, (∀ l, PartitionOf (Fintype.card V) l → 0 ≤ f l) ∧
    fromLabels a = ∑ l ∈ diagrams (Fintype.card V), C (f l)*schurPoly l
end JT

/- Power-sum generators. The Hall pairing acts on the whole determinant. -/
namespace JacobiTrudi
abbrev SymPoly := MvPolynomial ℕ ℚ
def hNat : ℕ → SymPoly
  | 0 => 1
  | m + 1 => (((m + 1 : ℕ) : ℚ)⁻¹) •
      ∑ k : Fin (m + 1), MvPolynomial.X (k.val + 1) * hNat (m - k.val)
def hSym : ℤ → SymPoly | Int.ofNat n => hNat n | Int.negSucc _ => 0
def jtMatrix {R : Type*} (h : ℤ → R) (l : List ℕ) (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => h ((row l i : ℤ) - i.val + j.val)
def jacobiTrudiPoly (l : List ℕ) (N : ℕ) : SymPoly := (jtMatrix hSym l N).det
def pWord (μ : List ℕ) : SymPoly := (μ.map MvPolynomial.X).prod
def zWeight (m : ℕ →₀ ℕ) : ℚ := ∏ k ∈ m.support, (k : ℚ) ^ (m k) * ((m k).factorial : ℚ)
def hallInner (f g : SymPoly) : ℚ := ∑ m ∈ f.support, f.coeff m * g.coeff m * zWeight m
def recordSym {h : ℕ} (F : Forest h) : SymPoly :=
  (((size F).factorial : ℚ)⁻¹) • ((words (size F) F).map pWord).sum
end JacobiTrudi

def Alphabet.widen {h : ℕ} (F : Forest h) : (k : ℕ) → Forest (h+k)
  | 0 => F | k+1 => liftHeight (Alphabet.widen F k)
def HookProduct.coef (F : Forest h) (i : ℕ) := schur F ((i+1)::List.replicate (size F-(i+1)) 1)
def Balanced.Ctree (d : ℕ) : Forest (d+2) := root (liftHeight (path d)+path (d+1)+leaf d)
end
set_option warn.sorry false

/- Record identities, finite witnesses and classifications. -/
theorem pruning_recursion {h : ℕ} (F : Forest h) :
    (cuts F).card = size F ∧
    (∀ q ∈ cuts F, 0 < q.1 ∧ q.1 + size q.2 = size F) ∧
    R F (fun _ => 1) = 1 ∧ (0 < size F → ∀ f : List ℕ → ℚ,
      (size F : ℚ) * R F f = ((cuts F).map fun q => R q.2 (fun μ => f (q.1 :: μ))).sum) := sorry
theorem integral_law {h : ℕ} (F : Forest h) :
    ∃ A : Multiset (List ℕ), A.card = (size F).factorial ∧
      (∀ μ ∈ A, μ.sum = size F ∧ ∀ k ∈ μ, 0 < k) ∧
      ∀ f : List ℕ → ℚ, (A.map f).sum = (size F).factorial * R F f := sorry
theorem power_sum_recursion {h : ℕ} (F : Forest h) (hn : 0 < size F) (p : ℕ → ℚ) :
    (size F : ℚ) * powerSum F p =
      ((cuts F).map fun q => p q.1 * powerSum q.2 p).sum := sorry
theorem character_class (l μ ν : List ℕ) (e : μ.Perm ν) : character l μ = character l ν := sorry

/- The two windows at order 25. -/
theorem connected_tree : T25.card = 1 ∧ size T25 = 25 := sorry
theorem window_sizes :
    {l | PartitionOf 25 l ∧ row l 1 ≤ 2}.ncard = 157 ∧
    {l | PartitionOf 25 l ∧ row l 2 ≤ 2}.ncard = 597 := sorry
theorem second_part (l : List ℕ) (p : PartitionOf 25 l) (h : row l 1 ≤ 2) : 0 < schur T25 l := sorry
theorem durfee_two (l : List ℕ) (p : PartitionOf 25 l) (h : row l 2 ≤ 2) : 0 < schur T25 l := sorry
theorem sharp_bound :
    (∀ l, PartitionOf 25 l → row l 2 ≤ 2 → 12517/10094700 ≤ schur T25 l) ∧
    schur T25 (2 :: List.replicate 23 1) = 12517/10094700 := sorry
theorem negative_coefficient :
    PartitionOf 25 outside ∧ row outside 2 = 3 ∧
    schur T25 outside = -35680876673/181704600 ∧ schur T25 outside < 0 := sorry
theorem escape :
    (∀ l, PartitionOf (size T25) l → row l 2 ≤ 2 → 0 < schur T25 l) ∧ ¬ SchurPositive T25 := sorry
theorem hook_calibration :
    size T4 = 4 ∧ (∀ l, PartitionOf 4 l → row l 1 ≤ 1 → 0 ≤ schur T4 l) ∧
    schur T4 [2,2] = -1/4 ∧ ¬ SchurPositive T4 := sorry

/- Diagram recurrences and stem tests. -/
theorem border_strip {r : ℕ} (a b : Fin (r+1) → ℕ) (k : ℕ)
    (μ : List ℕ) (hp : ∀ j ∈ μ, 0 < j) :
    distribute ((k+1) :: μ) (minor a b) =
      (∑ i, if k+1 ≤ a i then
        distribute μ (minor (Function.update a i (a i - (k+1))) b) else 0) +
      (∑ j, if k+1 ≤ b j then
        (-1 : ℚ)^k * distribute μ (minor a (Function.update b j (b j - (k+1)))) else 0) +
      ∑ j, ∑ i, if k+1 = a i + b j + 1 then
        (-1 : ℚ)^(i.val+j.val) * (-1 : ℚ)^(b j) *
          distribute μ (minor (a ∘ i.succAbove) (b ∘ j.succAbove)) else 0 := sorry
theorem path_spectrum (n : ℕ) (l : List ℕ) (p : PartitionOf n l) :
    schur (path n) l = if l.length ≤ 1 then 1 else 0 := sorry
theorem broom_criterion (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔ k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k) := sorry
theorem broom_obstruction (m k : ℕ) (hm : 1 ≤ m)
    (h : ¬(k ≤ 1 ∨ m = 1 ∨ (m = 2 ∧ Even k ∧ 8 ≤ k))) :
    PartitionOf (m+k) (obstruction m k) ∧ row (obstruction m k) 1 ≤ 2 ∧
      schur (broom m k) (obstruction m k) < 0 := sorry
theorem broom_window (m k : ℕ) (hm : 1 ≤ m) :
    SchurPositive (broom m k) ↔
      ∀ l, PartitionOf (m+k) l → row l 1 ≤ 2 → 0 ≤ schur (broom m k) l := sorry
theorem stem_support {h m : ℕ} (F : Forest h) (hm : 0 < m) (l : List ℕ)
    (p : PartitionOf (m + size F) l) (short : row l 0 < m) :
    schur (plant m F) l = 0 := sorry
theorem long_stem {h m : ℕ} (F : Forest h) (pos : 0 < size F) (le : size F ≤ m) :
    (F.card = 1 → schur (plant m F) [m, size F] = 0) ∧
    (2 ≤ F.card → schur (plant m F) [m, size F] ≤ -1 / (↑(m + size F : ℕ) : ℚ) ∧
      ¬ SchurPositive (plant m F)) := sorry
theorem height_invariant {h : ℕ} (F : Forest h) :
    size (liftHeight F) = size F ∧ R (liftHeight F) = R F := sorry
theorem multiplicative {h : ℕ} (A B : Forest h) (p : ℕ → ℚ) :
    powerSum (0 : Forest h) p = 1 ∧ powerSum (A+B) p = powerSum A p * powerSum B p := sorry
theorem isolated_vertex {h : ℕ} (F : Forest (h+1)) (p : SchurPositive F) :
    SchurPositive (F + leaf h) := sorry
theorem small_forests {h : ℕ} (F : Forest h) (bd : size F ≤ 3) : SchurPositive F := sorry
theorem repaired_fork : ¬ SchurPositive T4 ∧ SchurPositive (T4 + leaf 5) := sorry
theorem padding_criterion (k r : ℕ) :
    SchurPositive (pad (broom 2 k) r) ↔ k ≤ 1 ∨
      Even k ∧ (8 ≤ k ∨ ((k = 2 ∨ k = 6) ∧ 1 ≤ r) ∨ (k = 4 ∧ 3 ≤ r)) := sorry
theorem persistent_hook (t k r : ℕ) (odd : Odd k) (hk : 3 ≤ k) :
    schur (pad (broom (t+2) k) r) ((t+2) :: List.replicate (k+r) 1) < 0 ∧
    ¬ SchurPositive (pad (broom (t+2) k) r) := sorry

/- Vertex orders and uniqueness. -/
open Literal JT Alphabet Finset
variable {V : Type} [LinearOrder V] [Fintype V] {a : V → V → Prop} {h : ℕ} {F : Forest h}
theorem all_vertex_orders (o : Realizes.OrderSpec a univ) :
    ∃ G : Forest (Fintype.card V), Realizes a univ G ∧ (Positive a ↔ SchurPositive G) := sorry
theorem edge_expectation (M : Realizes a univ F) (f : List ℕ → ℚ) :
    R F f = (∑ L : Equiv.Perm V, f (edgeWord a univ L)) / (size F).factorial := sorry
theorem literal_iff (M : Realizes a univ F) : Positive a ↔ SchurPositive F := sorry
theorem diagram_index (n : ℕ) (l : List ℕ) : l ∈ diagrams n ↔ PartitionOf n l := sorry
theorem record_expansion (G : Forest h) :
    record G = ∑ l ∈ diagrams (size G), MvPolynomial.C (schur G l) * schurPoly l := sorry
theorem record_unique (G : Forest h) (f : List ℕ → ℚ)
    (e : record G = ∑ l ∈ diagrams (size G), MvPolynomial.C (f l) * schurPoly l)
    {l : List ℕ} (p : PartitionOf (size G) l) : schur G l = f l := sorry

/-- Universal equivalence and a full polynomial expansion for each forest. -/
theorem dictionary (G : Forest h) :
    (∀ {U : Type} [LinearOrder U] [Fintype U] {b : U → U → Prop}, Realizes.OrderSpec b univ →
      ∃ D : Forest (Fintype.card U), Realizes b univ D ∧ (Positive b ↔ SchurPositive D)) ∧
    (∀ {U : Type} [LinearOrder U] [Fintype U] {b : U → U → Prop} {j : ℕ} {D : Forest j},
      Realizes b univ D → (Positive b ↔ SchurPositive D)) ∧
    ∃ b : Fin (size G) → Fin (size G) → Prop, Realizes b univ G ∧ Realizes.OrderSpec b univ ∧
      (∀ f : List ℕ → ℚ, R G f =
        (∑ L : Equiv.Perm (Fin (size G)), f (edgeWord b univ L)) / (size G).factorial) ∧
      (fromLabels b = ∑ l ∈ diagrams (size G), MvPolynomial.C (schur G l) * schurPoly l) ∧
      (∀ c : List ℕ → ℚ, fromLabels b = ∑ l ∈ diagrams (size G), MvPolynomial.C (c l) * schurPoly l →
        ∀ l, PartitionOf (size G) l → c l = schur G l) ∧ (Positive b ↔ SchurPositive G) := sorry

/- Classical row formulas. -/
open JacobiTrudi
theorem character_eq_jacobiTrudi {n : ℕ} {l : List ℕ} (p : PartitionOf n l)
    (μ : List ℕ) (hμ : ∀ k ∈ μ, 0 < k) :
    character l μ = hallInner (pWord μ) (jacobiTrudiPoly l l.length) := sorry
theorem schur_eq_hallInner_jacobiTrudi (G : Forest h) (l : List ℕ) (hp : l.Pairwise (· ≥ ·))
    (N : ℕ) (hN : column l 0 ≤ N) :
    schur G l = hallInner (recordSym G) (jacobiTrudiPoly l N) := sorry

/- Persistent obstructions. -/
def branchTree (L : ℕ) : Forest 6 := root (L • leaf 4 + root (2 • leaf 3 + path 4))
theorem gap_forever (r : ℕ) :
    size (pad T25 r) = 25+r ∧
    (∀ l, PartitionOf (25+r) l → row l 2 ≤ 2 → 12517/10094700 ≤ schur (pad T25 r) l) ∧
    (∃ l, PartitionOf (25+r) l ∧ 3 ≤ row l 2 ∧ row l 0 ≤ 4 ∧ schur (pad T25 r) l < 0) ∧
    (∀ k, ∀ G : Forest (6+k), ¬SchurPositive (widen (pad T25 r) k + G)) := sorry
theorem infinite_blockers (L k : ℕ) (hl : 0 < L) (G : Forest (6+k)) :
    ¬SchurPositive (widen (branchTree L) k + G) := sorry
theorem permanent_family (L k : ℕ) (hl : 0 < L) (G : Forest (6+k))
    (M : Realizes a univ (widen (branchTree L) k + G)) : ¬Positive a := sorry
theorem negative_four (L : ℕ) (hl : 0 < L) (r : ℕ) :
    ∃ l, PartitionOf (L+8+r) l ∧ row l 0 ≤ 4 ∧ schur (pad (branchTree L) r) l < 0 := sorry

theorem no_mask (G : Forest h) {i : ℕ} (hi : i < size F)
    (low : ∀ j < i, HookProduct.coef F j = 0) (bad : HookProduct.coef F i < 0) :
    ¬SchurPositive (F+G) := sorry
theorem long_arm_blocker (s r : ℕ) (A : Forest h) (B : Forest (h+r))
    (gt : s+1+size (root B) ≤ r+1) (G : Forest ((h+r+1)+(s+1))) :
    ¬SchurPositive (plant (s+1) (root (plant r A) + root B) + G) := sorry
/-- The threshold L₀ is existential and can depend on d. -/
theorem balanced_family (d : ℕ) (hd : 3 ≤ d) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ k : ℕ, ∀ G : Forest (d+3+k),
      ∀ {U : Type} [LinearOrder U] [Fintype U] {b : U → U → Prop},
      Realizes b univ (widen (root (L • leaf (d+1) + Balanced.Ctree d)) k + G) → ¬Positive b := sorry
end Bonsai
