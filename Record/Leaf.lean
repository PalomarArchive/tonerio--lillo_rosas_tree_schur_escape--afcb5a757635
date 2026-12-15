module

public import Record.Union
public import Record.Reconstruct

/-! Pieri for adding an isolated vertex. -/

@[expose] public section
noncomputable section
namespace Bonsai.Moves

def Good (v : Spectrum) (d : ℕ) :=
  ∀ a b : Vec d, StrictAnti a → StrictAnti b → 0 ≤ v d a b

def scaled {h : ℕ} (F : Forest h) (s : ℚ) : Spectrum :=
  fun d a b => s * spectrum F d a b

variable {h : ℕ} {F : Forest h} {s : ℚ}

private theorem xterm {d : ℕ} (ok : Good (scaled F s) d)
    (a b : Vec d) (ha : StrictAnti a) (hb : StrictAnti b) (i : Fin d) :
    0 ≤ scaled F s d (lower a i 1) b := by
  rcases lower_or_repeat a ha i with good|⟨j,ne,e⟩
  · exact ok _ _ good hb
  · rw [scaled, repeat_left _ _ _ ne e, mul_zero]

private theorem yterm {d : ℕ} (ok : Good (scaled F s) d)
    (a b : Vec d) (ha : StrictAnti a) (hb : StrictAnti b) (j : Fin d) :
    0 ≤ scaled F s d a (lower b j 1) := by
  rcases lower_or_repeat b hb j with good|⟨i,ne,e⟩
  · exact ok _ _ ha good
  · rw [scaled, repeat_right _ _ _ ne e, mul_zero]

private theorem last_of_zero {d : ℕ} (a : Vec (d+1)) (ha : StrictAnti a)
    (i : Fin (d+1)) (e : a i = 0) : i = Fin.last d := by
  by_contra ne
  have h := ha (lt_of_le_of_ne (Fin.le_last i) ne)
  omega

theorem promote {d : ℕ} (ok : Good (scaled F s) (d+1))
    (base : ∀ a b : Vec d, StrictAnti a → StrictAnti b → (∀ i, 0 < a i) →
       (∀ j, 0 < b j) → 0 ≤ scaled F s d a b)
    (a b : Vec (d+1)) (ha : StrictAnti a) (hb : StrictAnti b) :
    0 ≤ action 1 (scaled F s) a b := by
  rw [action]
  refine add_nonneg (add_nonneg (Finset.sum_nonneg ?_) (Finset.sum_nonneg ?_))
    (Finset.sum_nonneg ?_)
  · intro i _
    split
    · exact xterm ok _ _ ha hb i
    · exact le_rfl
  · intro j _
    split
    · rw [Nat.sub_self, pow_zero, one_mul]; exact yterm ok _ _ ha hb j
    · exact le_rfl
  · intro j _
    apply Finset.sum_nonneg
    intro i _
    split
    · rename_i e
      have x : a i = 0 := by omega
      have y : b j = 0 := by omega
      have u := last_of_zero a ha i x
      have v := last_of_zero b hb j y
      subst i j
      rw [sign, ← two_mul, pow_mul, y, pow_zero]
      norm_num
      apply base _ _ (ha.comp_strictMono (Fin.strictMono_succAbove _))
        (hb.comp_strictMono (Fin.strictMono_succAbove _))
      · intro l
        change 0 < dropAt a (Fin.last d) l
        rw [dropAt, Fin.succAbove_last, Function.comp_apply, ← x]
        exact ha (Fin.castSucc_lt_last l)
      · intro l
        change 0 < dropAt b (Fin.last d) l
        rw [dropAt, Fin.succAbove_last, Function.comp_apply, ← y]
        exact hb (Fin.castSucc_lt_last l)
    · exact le_rfl

theorem leaf_positive {T : Forest (h+1)} (p : SchurPositive T) :
    SchurPositive (T + leaf h) := by
  have ok : ∀ d, Good (scaled T 1) d := by
    intro d a b ha hb
    rw [scaled, one_mul]
    exact (characterization T).mp p _ _ _ ha hb
  apply (characterization _).mpr
  intro d a b ha hb
  cases d with
  | zero =>
    rw [wrong_size _ _ _ (by rw [size_add, size_leaf]; simp [weight])]
  | succ d =>
    rw [pieri]
    have e := promote (ok _) (fun x y hx hy _ _ => ok _ _ _ hx hy) a b ha hb
    have eq : scaled T 1 = spectrum T := by funext r x y; rw [scaled, one_mul]
    rwa [eq] at e

end Bonsai.Moves
