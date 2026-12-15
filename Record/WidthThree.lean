module

public import Record.Minors

/-!
A width-three simplification. There are three rows in Frobenius notation,
with arms `(2,1,0)`. A positive complete-slot degree either kills a row or
leaves repeated rows (up to signs). Thus the six surviving terms use only
elementary slots. We prove the reduction for arbitrary leg lengths.
-/

@[expose] public section
namespace Bonsai.Minors
open Radix Scores

def delta (a b : ℕ) : ℚ := if a = b then 1 else 0

def pureTerm (l m n : ℕ) (s : Degrees 3) : ℚ :=
  if s.1 0 = 0 ∧ s.1 1 = 0 ∧ s.1 2 = 0 then
    delta (s.2 0) l * delta (s.2 1) m * delta (s.2 2) n else 0

private theorem hook_delta (a b x y : ℕ) :
    hook a b x y = if x ≤ a then (-1 : ℚ)^(a-x) * delta y (b+1+(a-x)) else 0 := by
  unfold hook delta
  split_ifs <;> first | omega | simp

set_option maxHeartbeats 1200000 in
theorem width_three (l m n : ℕ) (s : Degrees 3) :
    minor ![2,1,0] ![l,m,n] s =
      (pureTerm (l+3) (m+1) (n+2) s + pureTerm (l+2) (m+3) (n+1) s +
        pureTerm (l+1) (m+2) (n+3) s) -
      (pureTerm (l+3) (m+2) (n+1) s + pureTerm (l+1) (m+3) (n+2) s +
        pureTerm (l+2) (m+1) (n+3) s) := by
  simp only [minor, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, show ![2,1,0] (2 : Fin 3) = (0:ℕ) by rfl,
    show ![l,m,n] (2 : Fin 3) = n by rfl, hook_delta, pureTerm]
  by_cases h₀ : s.1 0 ≤ 2
  · by_cases h₁ : s.1 1 ≤ 1
    · by_cases h₂ : s.1 2 = 0
      · have a : s.1 0 = 0 ∨ s.1 0 = 1 ∨ s.1 0 = 2 := by omega
        have b : s.1 1 = 0 ∨ s.1 1 = 1 := by omega
        rcases a with e|e|e <;> rcases b with f|f <;> simp [e, f, h₂] <;> ring
      · simp [h₂]
    · simp [h₁, show s.1 1 ≠ 0 by omega]
  · simp [h₀, show s.1 0 ≠ 0 by omega]

variable {h : ℕ} {F : Forest h} {N : ℕ}

theorem pure_read (rep : Encodes F W₃ N) (sizeF : size F = 25)
    (l m n : ℕ) (wt : l+m+n = 25) (bd : m+26*n < 114) :
    total F (pureTerm l m n) = (extract N 0 (m+26*n) : ℚ) - H := by
  refine recover rep sizeF.le (by decide) (by decide) (by omega) _ ?_
  intro s hs
  simp only [pureTerm, delta, W₃, code, dot, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, show ![0,1,26] (2 : Fin 3) = (26:ℕ) by rfl, zero_mul, one_mul]
  simp only [degree, Fin.sum_univ_three, sizeF] at hs
  split_ifs <;> first | omega | norm_num

theorem coeff₃ (rep : Encodes F W₃ N) (sizeF : size F = 25) :
    coeff F ![2,1,0] ![13,5,1] = net (score₃ N) := by
  rw [coeff, funext (width_three 13 5 1), total_sub, total_add, total_add, total_add, total_add]
  rw [pure_read rep sizeF _ _ _ (by decide) (by decide),
      pure_read rep sizeF _ _ _ (by decide) (by decide),
      pure_read rep sizeF _ _ _ (by decide) (by decide),
      pure_read rep sizeF _ _ _ (by decide) (by decide),
      pure_read rep sizeF _ _ _ (by decide) (by decide),
      pure_read rep sizeF _ _ _ (by decide) (by decide)]
  simp only [score₃, net, Nat.cast_add]
  ring

end Bonsai.Minors
