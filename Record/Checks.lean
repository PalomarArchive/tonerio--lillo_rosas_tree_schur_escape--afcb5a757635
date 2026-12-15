module

public import Record.Scores

/-!
Closed arithmetic proofs. These do not read any external data. The witness
and the exact minimum in the two windows are in units of `1/25!`.
-/

@[expose] public section
namespace Bonsai.Checks
open Scores Table Radix

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 300000000

def gap : ℕ := 19233242801903370240000
def debt : ℕ := 3045897421447183489105920000

def square (N : ℕ) :=
  check (fun c => check (fun d => check (fun r =>
    let b := d+1+r
    let a := 23-(b+c+d)
    above (score₂ N a b c d) gap) (22-2*c-2*d)) (11-c)) 11

theorem two : square (top M₂) = true := by decide +kernel

theorem one : check (fun a => above (score₁ (top M₁) a) gap) 25 = true := by decide +kernel

theorem sharp : exactGain (score₁ (top M₁) 1) gap = true := by rfl

theorem three : exactLoss (score₃ (top M₃)) debt = true := by rfl

theorem hooks : check (fun a => above (score₁ (small M₁) a) 0) 4 = true := by rfl

theorem elbow : exactLoss (score₂ (small M₂) 1 1 0 0) 6 = true := by rfl

theorem square_bound {a b c d : ℕ} (ac : c < a) (bd : d < b) (size : a+b+c+d = 23) :
    (gap : ℚ) ≤ net (score₂ (top M₂) a b c d) := by
  have ok := check_spec (check_spec (check_spec two (i := c) (by omega)) (i := d) (by omega))
    (i := b-(d+1)) (by omega)
  change above (score₂ _ (23-((d+1+(b-(d+1)))+c+d)) (d+1+(b-(d+1))) c d) gap = true at ok
  rw [show d+1+(b-(d+1)) = b by omega, show 23-(b+c+d) = a by omega] at ok
  exact above_spec ok

end Bonsai.Checks
