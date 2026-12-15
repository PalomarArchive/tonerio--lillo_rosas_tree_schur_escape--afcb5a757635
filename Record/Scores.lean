module

public import Record.Points

/-! Signed addition on pairs of naturals. Neither account uses subtraction. -/

@[expose] public section
namespace Bonsai.Scores
open Radix

structure Z where
  pos : ℕ
  neg : ℕ

def net (x : Z) : ℚ := x.pos - (x.neg : ℚ)

def diff (x y : Z) : Z := ⟨x.pos+y.neg,x.neg+y.pos⟩

def alt (f : ℕ → Z) : ℕ → Z
  | 0 => f 0
  | i+1 => diff (f (i+1)) (alt f i)

def zig (a : ℕ) (f : ℕ → Z) : Z :=
  let v := alt f a
  if a%2 == 1 then ⟨v.neg,v.pos⟩ else v

theorem net_diff (x y : Z) : net (diff x y) = net x - net y := by
  simp only [diff, net, Nat.cast_add]
  ring

theorem net_zig (a : ℕ) (f : ℕ → Z) :
    net (zig a f) = ∑ i ∈ Finset.range (a+1), (-1 : ℚ)^i * net (f i) := by
  trans (-1 : ℚ)^a * net (alt f a)
  · unfold zig
    split
    · rename_i h
      have ho := Nat.odd_iff.mpr (beq_iff_eq.mp h)
      rw [ho.neg_pow, one_pow, neg_one_mul, net, net]
      ring
    · rename_i h
      have he : Even a := Nat.even_iff.mpr (by simp only [beq_iff_eq] at h; omega)
      rw [he.neg_pow, one_pow, one_mul]
  · induction a with
    | zero => simp [alt]
    | succ a ih =>
      rw [Finset.sum_range_succ, ← ih, alt, net_diff, pow_succ]
      ring

def score₁ (N a : ℕ) := zig a fun i => ⟨extract N 0 (a-i), H⟩

def score₂ (N a b c d : ℕ) := zig c fun j => zig a fun i =>
  ⟨extract N (c-j) (b+1+i + 26*(d+1+j)), extract N (c-j) (b+1+j + 26*(d+1+i))⟩

/-- The six terms left by the determinant at `(2,1,0 | 13,5,1)`. -/
def score₃ (N : ℕ) : Z :=
  let u := fun y z => extract N 0 (y+26*z)
  ⟨u 6 3 + u 8 2 + u 7 4, u 7 2 + u 8 3 + u 6 4⟩

def above (x : Z) (g : ℕ) : Bool := Nat.ble (x.neg+g) x.pos

def exactGain (x : Z) (g : ℕ) : Bool := Nat.beq (x.neg+g) x.pos

def exactLoss (x : Z) (g : ℕ) : Bool := Nat.beq (x.pos+g) x.neg

theorem above_spec {x : Z} {g : ℕ} (e : above x g = true) : (g : ℚ) ≤ net x := by
  rw [net, le_sub_iff_add_le, add_comm]
  exact_mod_cast Nat.le_of_ble_eq_true e

theorem gain_spec {x : Z} {g : ℕ} (e : exactGain x g = true) : net x = (g : ℚ) := by
  rw [net, sub_eq_iff_eq_add, add_comm]
  exact_mod_cast (Nat.eq_of_beq_eq_true e).symm

theorem loss_spec {x : Z} {g : ℕ} (e : exactLoss x g = true) : net x = -(g : ℚ) := by
  have h : (x.pos : ℚ) + g = x.neg := by exact_mod_cast Nat.eq_of_beq_eq_true e
  rw [net, ← h]
  ring

def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && check f i

theorem check_spec {f : ℕ → Bool} {n : ℕ} (ok : check f n = true) {i : ℕ} (lt : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | h
    · exact ok.1
    · exact ih ok.2 h

end Bonsai.Scores
