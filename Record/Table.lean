module

public import Record.Families

/-!
Tabulation of the deletion equations. An operator `M k` implements
multiplication by the chosen value of `p k`. `M` can use shifts, even when
the arguments have several million bits.
-/

@[expose] public section
namespace Bonsai.Table
open Family

abbrev Op := ℕ → ℕ → ℕ

def Acts (M : Op) (p : ℕ → ℕ) := ∀ k x : ℕ, 0 < k → M k x = p k * x

/-- `i` runs from 0 to `c-1`. -/
def accumulate (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accumulate f i + f i

theorem accumulate_sum (f : ℕ → ℕ) (c : ℕ) :
    accumulate f c = ∑ i ∈ Finset.range c, f i := by
  induction c <;> simp_all [accumulate, Finset.sum_range_succ]

/-- The five entries indexed by the length of a path. -/
structure Row where
  z : ℕ
  o : ℕ
  t : ℕ
  u : ℕ
  v : ℕ

def blank : Row := ⟨0,0,0,0,0⟩

def get (x : Row) : ℕ → ℕ
  | 0 => x.z
  | 1 => x.o
  | 2 => x.t
  | 3 => x.u
  | _ => x.v

/-- One update, including all path-suffix prunings. -/
def entry (M : Op) (a b s : ℕ) (U V X : Row) (c : ℕ) : ℕ :=
  let n := a+b+c+1
  (M (n+1) 1 * n.factorial + M (b+c+1) s * (n.factorial / (a+1).factorial)) +
    M 1 (get U c * a + get V c * b) +
    accumulate (fun i => M (i+1) (get X (c-1-i)) * (n.factorial / (n-i).factorial)) c

def fill (M : Op) (a b s : ℕ) (U V : Row) : Row :=
  let f := entry M a b s U V
  let z := f blank 0
  let o := f ⟨z,0,0,0,0⟩ 1
  let t := f ⟨z,o,0,0,0⟩ 2
  let u := f ⟨z,o,t,0,0⟩ 3
  let v := f ⟨z,o,t,u,0⟩ 4
  ⟨z,o,t,u,v⟩

theorem equation (M : Op) (a b s : ℕ) (U V : Row) (c : ℕ) (hc : c ≤ 4) :
    get (fill M a b s U V) c = entry M a b s U V (fill M a b s U V) c := by
  rcases five_cases c hc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Star and the three child-leaf counts in a layer. -/
structure Layer where
  s : ℕ
  none : Row
  one : Row
  two : Row

def start : Layer := ⟨0,blank,blank,blank⟩

def step (M : Op) (a : ℕ) (l : Layer) : Layer :=
  let s := M (a+1) 1 * a.factorial + M 1 (l.s * a)
  let u := fill M a 0 s l.none blank
  let v := fill M a 1 s l.one u
  let w := fill M a 2 s l.two v
  ⟨s,u,v,w⟩

def table (M : Op) : ℕ → Layer
  | 0 => step M 0 start
  | a+1 => step M (a+1) (table M a)

def top (M : Op) := (table M 17).two.v

def small (M : Op) := (table M 0).two.z

variable {M : Op} {p : ℕ → ℕ}

def RightRow (p : ℕ → ℕ) (a b : ℕ) (r : Row) : Prop :=
  ∀ c, c ≤ 4 → get r c = value (branch a b c) p

theorem fill_correct (act : Acts M p) (a b s : ℕ) (U V : Row)
    (es : s = value (star a) p)
    (hu : 0 < a → RightRow p (a-1) b U)
    (hv : 0 < b → RightRow p a (b-1) V) :
    RightRow p a b (fill M a b s U V) := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc
    have ua : get U c * a = value (branch (a-1) b c) p * a := by
      by_cases h : 0 < a
      · rw [hu h _ hc]
      · rw [Nat.eq_zero_of_not_pos h, mul_zero, mul_zero]
    have vb : get V c * b = value (branch a (b-1) c) p * b := by
      by_cases h : 0 < b
      · rw [hv h _ hc]
      · rw [Nat.eq_zero_of_not_pos h, mul_zero, mul_zero]
    rw [equation _ _ _ _ _ _ _ hc, entry, branch_step a b c p hc]
    rw [act _ _ (Nat.succ_pos _), act _ _ (Nat.succ_pos _), act 1 _ (by decide),
      ua, vb, ← es, mul_one, accumulate_sum, suffix]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [act _ _ (Nat.succ_pos _), ih _ (by omega) (by omega)]

structure Correct (p : ℕ → ℕ) (a : ℕ) (l : Layer) : Prop where
  s : l.s = value (star a) p
  none : RightRow p a 0 l.none
  one : RightRow p a 1 l.one
  two : RightRow p a 2 l.two

theorem step_correct (act : Acts M p) (a : ℕ) (l : Layer)
    (prev : 0 < a → Correct p (a-1) l) : Correct p a (step M a l) := by
  have s : (step M a l).s = value (star a) p := by
    have u : l.s * a = value (star (a-1)) p * a := by
      by_cases h : 0 < a
      · rw [(prev h).s]
      · rw [Nat.eq_zero_of_not_pos h, mul_zero, mul_zero]
    rw [star_step, step]
    dsimp only
    rw [act _ _ (Nat.succ_pos _), act 1 _ (by decide), mul_one, u]
  have e₀ : RightRow p a 0 (step M a l).none :=
    fill_correct act a 0 _ l.none blank s (fun h => (prev h).none) (by omega)
  have e₁ : RightRow p a 1 (step M a l).one :=
    fill_correct act a 1 _ l.one _ s (fun h => (prev h).one) (fun _ => e₀)
  have e₂ : RightRow p a 2 (step M a l).two :=
    fill_correct act a 2 _ l.two _ s (fun h => (prev h).two) (fun _ => e₁)
  exact ⟨s,e₀,e₁,e₂⟩

theorem table_correct (act : Acts M p) (a : ℕ) : Correct p a (table M a) := by
  induction a with
  | zero => exact step_correct act _ _ (by omega)
  | succ a ih => exact step_correct act _ _ (fun _ => ih)

theorem top_correct (act : Acts M p) : top M = value T25 p :=
  (table_correct act 17).two 4 (by decide)

theorem small_correct (act : Acts M p) : small M = value T4 p := by
  have e := (table_correct act 0).two 0 (by decide)
  rw [branch, zero_smul, zero_add, arm, add_zero] at e
  exact e

end Bonsai.Table
