module

public import Record.Pruning

/-!
# A border-strip rule directly from the hook determinant

Write arms and legs in their current order, even after a move. A crossing
from the elementary to the complete side deletes one row and one column.
The identity in `contract` is the coefficient version of `H(z)E(-z)=1`.
-/

@[expose] public section
namespace Bonsai.Moves

abbrev Vec (d : ℕ) := Fin d → ℕ
variable {d : ℕ}

def χ (a b : Vec d) (μ : List ℕ) : ℚ := distribute μ (minor a b)

def lower (a : Vec d) (i : Fin d) (k : ℕ) : Vec d := Function.update a i (a i-k)

def dropAt (a : Vec (d+1)) (i : Fin (d+1)) : Vec d := a ∘ i.succAbove

def cycleStep (k : ℕ) (f : Degrees d → ℚ) (s : Degrees d) :=
  ∑ i, (f (raise s.1 i k, s.2) + (-1 : ℚ)^(k-1) * f (s.1, raise s.2 i k))

theorem dist_add (μ : List ℕ) (f g : Degrees d → ℚ) :
    distribute μ (fun s => f s + g s) = distribute μ f + distribute μ g := by
  induction μ generalizing f g with
  | nil => rfl
  | cons k μ ih =>
    rw [distribute, distribute, distribute, ← ih]
    apply congrArg (distribute μ)
    funext s
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring

theorem dist_mul (μ : List ℕ) (x : ℚ) (f : Degrees d → ℚ) :
    distribute μ (fun s => x * f s) = x * distribute μ f := by
  induction μ generalizing f with
  | nil => rfl
  | cons k μ ih =>
    rw [distribute, distribute, ← ih]
    apply congrArg (distribute μ)
    funext s
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring

theorem dist_zero (μ : List ℕ) : distribute (d := d) μ (fun _ => 0) = 0 := by
  simpa using dist_mul μ 0 (fun _ : Degrees d => 0)

theorem dist_sum {α : Type} (μ : List ℕ) (S : Finset α) (f : α → Degrees d → ℚ) :
    distribute μ (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, distribute μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [dist_zero]
  | @insert i S hi ih => simp only [Finset.sum_insert hi, dist_add, ih]

theorem dist_if (μ : List ℕ) (P : Prop) [Decidable P] (f : Degrees d → ℚ) :
    distribute μ (fun s => if P then f s else 0) = if P then distribute μ f else 0 := by
  by_cases h : P <;> simp [h, dist_zero]

/-- The product of a hook cofactor and the residual two-slot coefficient. -/
def link (i j : Fin (d+1)) (k t : ℕ) (f : Degrees d → ℚ) (s : Degrees (d+1)) : ℚ :=
  if s.1 i + s.2 j + k = t then
    (-1)^(s.2 j) * f (dropAt s.1 i, dropAt s.2 j) else 0

private theorem dropAt_hit (v : Vec (d+1)) (i : Fin (d+1)) (k : ℕ) :
    dropAt (raise v i k) i = dropAt v i := by
  funext u
  simp [dropAt, raise, Fin.succAbove_ne]

private theorem dropAt_other (v : Vec (d+1)) (i : Fin (d+1)) (a : Fin d) (k : ℕ) :
    dropAt (raise v (i.succAbove a) k) i = raise (dropAt v i) a k := by
  funext u
  simp [dropAt, raise, Fin.succAbove_right_injective.eq_iff]

private theorem cancel (w : ℕ) (hw : 0 < w) :
    (-1 : ℚ)^(w-1) * (-1)^w = -1 := by
  rw [← pow_add, (show Odd (w-1+w) from Nat.odd_iff.mpr (by omega)).neg_pow, one_pow]

private theorem link_step (i j : Fin (d+1)) (k t w : ℕ) (hw : 0 < w)
    (f : Degrees d → ℚ) :
    cycleStep w (link i j k t f) = link i j k t (cycleStep w f) := by
  funext s
  rw [cycleStep, Finset.sum_add_distrib, Fin.sum_univ_succAbove _ i,
    Fin.sum_univ_succAbove (fun u => (-1 : ℚ)^(w-1) * link i j k t f (s.1, raise s.2 u w)) j,
    add_add_add_comm]
  have rem : link i j k t f (raise s.1 i w, s.2) +
      (-1 : ℚ)^(w-1) * link i j k t f (s.1, raise s.2 j w) = 0 := by
    simp only [link, dropAt_hit, show ∀ x : Vec (d+1), ∀ a, raise x a w a = x a+w by
      intro x a; simp [raise]]
    rw [add_right_comm (s.1 i) w, add_assoc (s.1 i) (s.2 j) w]
    split
    · rw [pow_add]
      have e := congrArg (fun z : ℚ => z * ((-1 : ℚ)^(s.2 j) * f (dropAt s.1 i, dropAt s.2 j))) (cancel w hw)
      linarith
    · ring
  rw [rem, zero_add, ← Finset.sum_add_distrib]
  have no (x : Vec (d+1)) (a : Fin (d+1)) (b : Fin d) :
      raise x (a.succAbove b) w a = x a := by simp [raise, (a.succAbove_ne b).symm]
  simp only [link, dropAt_other, no, cycleStep]
  split
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  · simp

theorem contract (i j : Fin (d+1)) (k t : ℕ) (μ : List ℕ)
    (pos : ∀ w ∈ μ, 0 < w) (f : Degrees d → ℚ) :
    distribute μ (link i j k t f) = if k = t then distribute μ f else 0 := by
  induction μ generalizing f with
  | nil => simp [link, distribute, dropAt, Function.comp_def]; rfl
  | cons w μ ih =>
    rw [List.forall_mem_cons] at pos
    change distribute μ (cycleStep w (link i j k t f)) = _
    rw [link_step i j k t w pos.1, ih pos.2]
    rfl

private theorem lowX (a b x y k : ℕ) (h : k ≤ a) :
    hook a b (x+k) y = hook (a-k) b x y := by
  simp only [hook, show x+k ≤ a ↔ x ≤ a-k by omega, show a-(x+k) = a-k-x by omega]

private theorem lowY (a b x y k : ℕ) (h : k ≤ b) :
    hook a b x (y+k) = hook a (b-k) x y := by
  simp only [hook, show y+k = b+1+(a-x) ↔ y = b-k+1+(a-x) by omega]

theorem cross_sign (a b x y k : ℕ) (h : b < k) :
    (-1 : ℚ)^(k-1) * hook a b x (y+k) =
      if x+y+k = a+b+1 then (-1)^b * (-1)^y else 0 := by
  rw [hook]
  split_ifs with h₁ h₂
  · rw [← pow_add, ← pow_add]
    rw [show k-1+(a-x) = b+y+2*(k-1-b) by omega, pow_add, pow_mul]
    norm_num
  · omega
  · omega
  · ring

/-- Moving in the complete slots removes boxes on the arm side. -/
theorem moveX (a b : Vec d) (i : Fin d) (k : ℕ) (s : Degrees d) :
    minor a b (raise s.1 i k, s.2) = if k ≤ a i then minor (lower a i k) b s else 0 := by
  split
  · rename_i h
    apply congrArg Matrix.det
    ext r c
    by_cases e : r = i
    · subst r
      simp [raise, lower, lowX _ _ _ _ _ h]
    · simp [raise, lower, e]
  · rename_i h
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [raise, hook, show ¬s.1 i + k ≤ a i by omega]

/-- A noncrossing move in an elementary slot. -/
theorem moveY (a b : Vec d) (j : Fin d) (k : ℕ) (s : Degrees d) (h : k ≤ b j) :
    minor a b (s.1, raise s.2 j k) = minor a (lower b j k) s := by
  apply congrArg Matrix.det
  ext r c
  by_cases e : c = j
  · subst c
    simp [raise, lower, lowY _ _ _ _ _ h]
  · simp [raise, lower, e]

def sign (i j : Fin (d+1)) (b : Vec (d+1)) : ℚ := (-1)^(i.val+j.val) * (-1)^(b j)

/-- Expanding along the crossed column puts precisely one `link` in each term. -/
theorem cross (a b : Vec (d+1)) (j : Fin (d+1)) (k : ℕ) (s : Degrees (d+1)) (h : b j < k) :
    (-1 : ℚ)^(k-1) * minor a b (s.1, raise s.2 j k) =
      ∑ i, sign i j b * link i j k (a i + b j + 1) (minor (dropAt a i) (dropAt b j)) s := by
  rw [minor, Matrix.det_succ_column _ j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have sub : (Matrix.of (fun x y => hook (a x) (b y) (s.1 x) (raise s.2 j k y))).submatrix
      i.succAbove j.succAbove = Matrix.of (fun x y => hook (dropAt a i x) (dropAt b j y)
        (dropAt s.1 i x) (dropAt s.2 j y)) := by
    ext x y
    simp [dropAt, raise, Fin.succAbove_ne]
  simp only [Matrix.of_apply, sub, show raise s.2 j k j = s.2 j+k by simp [raise]]
  rw [← mul_assoc, mul_left_comm ((-1 : ℚ)^(k-1)), cross_sign _ _ _ _ _ h]
  unfold sign link minor
  split <;> ring

end Bonsai.Moves
