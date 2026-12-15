module

public import Record.Definitions

@[expose] public section
namespace Bonsai

/-- Adjoin a stem of `m` vertices above the forest. -/
def plant {h : ℕ} : (m : ℕ) → Forest h → Forest (h+m)
  | 0, F => F
  | m+1, F => root (plant m F)

/-- A broom, counting the vertex bearing the leaves on the stem. -/
def broom (m k : ℕ) : Forest (1+m) := plant m (k • leaf 0)

/-- An explicit test shape used for brooms outside the positive cases. -/
def obstruction (m k : ℕ) : List ℕ :=
  if Even k then m :: 2 :: List.replicate (k-2) 1 else m :: List.replicate k 1

/-- Adjoin `r` isolated vertices as new components. -/
def pad {h : ℕ} (F : Forest (h+1)) (r : ℕ) := F + r • leaf h

end Bonsai
