module

public import Record.Radix

/-!
At each rank, multiply by `p k = ∑ Xᵢ^k + (-1)^(k-1) ∑ Yᵢ^k`.
We choose the largest weight on the complete side. In particular the
subtraction for even `k` is exact in the naturals.
-/

@[expose] public section
namespace Bonsai.Radix
open Table

def W₁ : Degrees 1 := (fun _ => 1, fun _ => 0)

def W₂ : Degrees 2 := (![0,676], ![1,26])

/-- At the width-three target, the only nonzero determinant terms have
all three complete degrees zero. Their low addresses are at most 112. -/
def W₃ : Degrees 3 := (fun _ => 114, ![0,1,26])

def jump (x e : ℕ) := x <<< (152*e)

def join (k x y : ℕ) := if k%2 == 1 then x+y else x-y

def M₁ (k x : ℕ) := join k (jump x k) x

def M₂ (k x : ℕ) := join k (x + jump x (676*k)) (jump x k + jump x (26*k))

def M₃ (k x : ℕ) := join k (jump x (114*k) * 3) (x + jump x k + jump x (26*k))

theorem jump_eq (x e : ℕ) : jump x e = x * B^e := by
  rw [jump, Nat.shiftLeft_eq, pow_mul, B]

private theorem act (M : Op) (a b : ℕ → ℕ)
    (e : ∀ k x, M k x = join k (x * a k) (x * b k)) : Acts M (fun k => M k 1) := by
  intro k x _
  dsimp only
  rw [e, e, one_mul, one_mul, join, join]
  split
  · ring
  · rw [mul_comm (_ - _), Nat.mul_sub]

theorem acts₁ : Acts M₁ (fun k => M₁ k 1) := by
  apply act _ (fun k => B^k) (fun _ => 1)
  intro k x
  rw [M₁, jump_eq, mul_one]

theorem acts₂ : Acts M₂ (fun k => M₂ k 1) := by
  apply act _ (fun k => 1 + B^(676*k)) (fun k => B^k + B^(26*k))
  intro k x
  simp only [M₂, jump_eq, mul_add, mul_one]

theorem acts₃ : Acts M₃ (fun k => M₃ k 1) := by
  apply act _ (fun k => B^(114*k)*3) (fun k => 1 + B^k + B^(26*k))
  intro k x
  simp only [M₃, jump_eq, mul_add, mul_one, mul_assoc]

private theorem join_cast {k : ℕ} (hk : 0 < k) (x y : ℕ) (le : y ≤ x) :
    (join k x y : ℚ) = (x : ℚ) + (-1 : ℚ)^(k-1) * y := by
  unfold join
  split
  · rename_i h
    have he : Even (k-1) := Nat.even_iff.mpr (by simp only [beq_iff_eq] at h; omega)
    rw [he.neg_pow, one_pow, one_mul, Nat.cast_add]
  · rename_i h
    have ho : Odd (k-1) := Nat.odd_iff.mpr (by simp only [beq_iff_eq] at h; omega)
    rw [ho.neg_pow, one_pow, neg_one_mul, Nat.cast_sub le, sub_eq_add_neg]

theorem point₁ : Point W₁ B (fun k => M₁ k 1) := by
  intro k hk
  dsimp only
  rw [M₁, jump_eq, one_mul, join_cast hk _ _ (Nat.one_le_pow k B (by decide))]
  simp [W₁]

theorem point₂ : Point W₂ B (fun k => M₂ k 1) := by
  intro k hk
  have pos : 1 < B := by decide
  have h : B^k + B^(26*k) ≤ 1 + B^(676*k) := by
    have q := Nat.pow_le_pow_right (show 0 < B by omega) (show k ≤ 26*k by omega)
    have r := Nat.pow_le_pow_right (show 0 < B by omega) (show 26*k+1 ≤ 676*k by omega)
    rw [pow_succ] at r
    have := Nat.mul_le_mul_left (B^(26*k)) (show 2 ≤ B by omega)
    omega
  simp only [M₂, jump_eq, one_mul, join_cast hk _ _ h, W₂, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.zero_mul, pow_zero,
    Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  ring

theorem point₃ : Point W₃ B (fun k => M₃ k 1) := by
  intro k hk
  have pos : 0 < B := by decide
  have h : 1 + B^k + B^(26*k) ≤ B^(114*k) * 3 := by
    have q := Nat.pow_le_pow_right pos (show k ≤ 114*k by omega)
    have r := Nat.pow_le_pow_right pos (show 26*k ≤ 114*k by omega)
    have := Nat.pow_pos pos (n := 114*k)
    omega
  simp only [M₃, jump_eq, one_mul, join_cast hk _ _ h, W₃, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, show ![0,1,26] (2 : Fin 3) = (26:ℕ) by rfl,
    Nat.zero_mul, pow_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat]
  ring

end Bonsai.Radix
