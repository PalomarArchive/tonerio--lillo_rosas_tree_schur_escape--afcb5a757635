module

public import Record.Scores

/-! Expand actual Giambelli determinants. The `hit` predicates are just
Kronecker deltas on the exponent vectors; the weights in `Points` are
injective on the necessary fibres by elementary inequalities. -/

@[expose] public section
noncomputable section
namespace Bonsai.Minors
open Multiset Radix Scores
variable {h d : ℕ}

/-- A fixed-rank version of the coefficient, in factorial units. -/
def coeff (F : Forest h) (a b : Fin d → ℕ) : ℚ := total F (minor a b)

theorem identify (F : Forest h) (l : List ℕ) (a b : Fin d → ℕ)
    (r : rank l = d)
    (ar : ∀ i : Fin d, row l i - (i.val + 1) = a i)
    (le : ∀ i : Fin d, column l i - (i.val + 1) = b i) :
    (size F).factorial * schur F l = coeff F a b := by
  subst d
  rw [coeff, total_law, schur]
  unfold character
  rw [← funext ar, ← funext le]

theorem total_congr {F : Forest h} {f g : Degrees d → ℚ}
    (hfg : ∀ v, f v = g v) : total F f = total F g := by rw [funext hfg]

theorem total_sum {F : Forest h} (n : ℕ) (g : ℕ → Degrees d → ℚ) :
    total F (fun v => ∑ i ∈ Finset.range n, (-1 : ℚ)^i * g i v) =
    ∑ i ∈ Finset.range n, (-1 : ℚ)^i * total F (g i) := by
  simp only [total, Finset.mul_sum, sum_map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← sum_map_mul_left]
  apply congrArg Multiset.sum
  apply map_congr rfl
  intros
  ring

theorem total_sub (F : Forest h) (f g : Degrees d → ℚ) :
    total F (fun v => f v - g v) = total F f - total F g := by
  simp only [total, mul_sub, sum_map_sub]

theorem total_add (F : Forest h) (f g : Degrees d → ℚ) :
    total F (fun v => f v + g v) = total F f + total F g := by
  simp only [total, mul_add, sum_map_add]

def tile (a b i x y : ℕ) : ℚ := if x+i = a ∧ y = b+1+i then 1 else 0

theorem hook_sum (a b x y : ℕ) :
    hook a b x y = ∑ i ∈ Finset.range (a+1), (-1 : ℚ)^i * tile a b i x y := by
  rw [Finset.sum_eq_single_of_mem (a-x) (Finset.mem_range.mpr (by omega))]
  · unfold hook tile
    split_ifs <;> first | omega | simp
  · intro i _ ne
    simp [tile, show x+i ≠ a by omega]

def hit₁ (a b i : ℕ) (s : Degrees 1) := tile a b i (s.1 0) (s.2 0)

theorem coeff₁ {F : Forest h} {N : ℕ} (rep : Encodes F W₁ N)
    (hf : size F ≤ 25) (A L : Fin 1 → ℕ) (a b : ℕ) (a₀ : A 0 = a) (b₀ : L 0 = b)
    (wt : a+b+1 = size F) : coeff F A L = net (score₁ N a) := by
  trans total F (fun s => ∑ i ∈ Finset.range (a+1), (-1 : ℚ)^i * hit₁ a b i s)
  · apply total_congr
    intro s
    rw [minor, Matrix.det_fin_one, Matrix.of_apply, a₀, b₀, hook_sum]
    rfl
  rw [total_sum _ (hit₁ a b), score₁, net_zig]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  congr 1
  refine recover rep hf (by decide) (by decide) (c := 0) (i := a-i) (by omega) _ ?_
  intro s hs
  simp only [hit₁, tile, degree, code, dot, W₁, Fin.sum_univ_one, one_mul, zero_mul, add_zero] at *
  split_ifs <;> first | omega | rfl

def direct (a b c d i j : ℕ) (s : Degrees 2) :=
  tile a b i (s.1 0) (s.2 0) * tile c d j (s.1 1) (s.2 1)

def crossed (a b c d i j : ℕ) (s : Degrees 2) :=
  tile a d i (s.1 0) (s.2 1) * tile c b j (s.1 1) (s.2 0)

theorem minor₂ (A L : Fin 2 → ℕ) (a b c d : ℕ)
    (a₀ : A 0 = a) (b₀ : L 0 = b) (a₁ : A 1 = c) (b₁ : L 1 = d) (s : Degrees 2) :
    minor A L s = ∑ j ∈ Finset.range (c+1), (-1 : ℚ)^j *
      ∑ i ∈ Finset.range (a+1), (-1 : ℚ)^i *
        (direct a b c d i j s - crossed a b c d i j s) := by
  simp only [minor, Matrix.det_fin_two, Matrix.of_apply, a₀, b₀, a₁, b₁, hook_sum]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  unfold direct crossed
  ring

/-- Decode the last three exponents. Homogeneity recovers the first. -/
theorem unique₂ (s : Degrees 2) (hp : degree s ≤ 25) (x y z : ℕ) (ht : x+y+z ≤ 25) :
    code W₂ s = 676*x + (y+26*z) ↔ s.1 1 = x ∧ s.2 0 = y ∧ s.2 1 = z := by
  simp only [W₂, degree, code, dot, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_mul, one_mul] at *
  constructor
  · intro eq
    have hx : s.1 1 = x := by omega
    omega
  · rintro ⟨hx,hy,hz⟩
    rw [hx, hy, hz, zero_add]

theorem pair_term {F : Forest h} {N : ℕ} (rep : Encodes F W₂ N) (hf : size F ≤ 25)
    (a b c d : ℕ) (wt : a+b+c+d+2 = size F) (i j : ℕ) (hi : i ≤ a) (hj : j ≤ c) :
    total F (fun s => direct a b c d i j s - crossed a b c d i j s) =
      net ⟨extract N (c-j) (b+1+i + 26*(d+1+j)), extract N (c-j) (b+1+j + 26*(d+1+i))⟩ := by
  have plain : total F (direct a b c d i j) =
      (extract N (c-j) (b+1+i + 26*(d+1+j)) : ℚ) - H := by
    refine recover rep hf (by decide) (by decide) (by omega) _ ?_
    intro s hs
    simp only [unique₂ s (hs.trans_le hf) (c-j) (b+1+i) (d+1+j) (by omega)]
    simp only [degree, Fin.sum_univ_two] at hs
    unfold direct tile
    split_ifs <;> first | omega | norm_num
  have cross : total F (crossed a b c d i j) =
      (extract N (c-j) (b+1+j + 26*(d+1+i)) : ℚ) - H := by
    refine recover rep hf (by decide) (by decide) (by omega) _ ?_
    intro s hs
    simp only [unique₂ s (hs.trans_le hf) (c-j) (b+1+j) (d+1+i) (by omega)]
    simp only [degree, Fin.sum_univ_two] at hs
    unfold crossed tile
    split_ifs <;> first | omega | norm_num
  rw [total_sub, plain, cross, net]
  ring

theorem coeff₂ {F : Forest h} {N : ℕ} (rep : Encodes F W₂ N)
    (hf : size F ≤ 25) (A L : Fin 2 → ℕ)
    (a b c d : ℕ) (a₀ : A 0 = a) (b₀ : L 0 = b) (a₁ : A 1 = c) (b₁ : L 1 = d)
    (wt : a+b+c+d+2 = size F) : coeff F A L = net (score₂ N a b c d) := by
  rw [coeff, funext (minor₂ A L a b c d a₀ b₀ a₁ b₁), score₂, net_zig]
  rw [total_sum _ (fun j s => ∑ i ∈ Finset.range (a+1), (-1 : ℚ)^i *
    (direct a b c d i j s - crossed a b c d i j s))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [net_zig, total_sum _ (fun i s => direct a b c d i j s - crossed a b c d i j s)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact pair_term rep hf a b c d wt i j (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

end Bonsai.Minors
