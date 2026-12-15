module

public import Record.Broom.Padding

/-!
Transfer the finite barrier through up to three leaf additions. Only the
first transfer needs the hook reserve. New terms entering from higher
ranks cannot occur: branching never decreases the Durfee size of a shape
to which a box is added.
-/

@[expose] public section
namespace Bonsai.Brooms
open Moves

/-- A lower bound, keeping three units from the hooks on the first step. -/
def floorAt : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, a,b,u,v => barrier a b u v
  | r+1, a,b,u,v =>
    if u < a ∧ v < b then
      floorAt r (a-1) b u v + (if 0 < u then floorAt r a b (u-1) v else 0) +
      (floorAt r a (b-1) u v + if 0 < v then floorAt r a b u (v-1) else 0) +
      if u = 0 ∧ v = 0 ∧ r = 0 then 3 else 0
    else 0

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 20000 in
theorem low_layers : ∀ a b u v : Fin 8,
    let n := a.val+b.val+u.val+v.val
    ((n = 3 ∨ n = 7) → 0 ≤ floorAt 1 a b u v) ∧
    (n = 7 → 0 ≤ floorAt 3 a b u v) ∧
    (0 < u.val → 0 < v.val → n ≤ 6 → 0 ≤ floorAt 1 a b u v ∧ 0 ≤ floorAt 2 a b u v) := by
  decide +kernel

theorem floor_bound (k r : ℕ) (even : Even k) (a b u v : ℕ)
    (ha : u ≤ a) (hb : v ≤ b) (w : a+b+u+v = k+r) :
    (floorAt r a b u v : ℚ) ≤ P 1 k r 2 ![a,u] ![b,v] := by
  induction r generalizing a b u v with
  | zero =>
    rw [P_zero, floorAt]
    exact barrier_bound k a b u v ha hb w
  | succ r ih =>
    rw [floorAt]
    split
    · rename_i ord
      have hx := ih (a-1) b u v (by omega) hb (by omega)
      have hy := ih a (b-1) u v ha (by omega) (by omega)
      rw [P_succ, q_act _ a b u v ord.1 ord.2]
      push_cast
      refine add_le_add (add_le_add (add_le_add hx ?_) (add_le_add hy ?_)) ?_
      · split
        · exact ih _ _ _ _ (by omega) hb (by omega)
        · exact le_rfl
      · split
        · exact ih _ _ _ _ ha (by omega) (by omega)
        · exact le_rfl
      · by_cases e : u = 0 ∧ v = 0
        · obtain ⟨rfl,rfl⟩ := e
          simp only [true_and, ↓reduceIte]
          by_cases z : r = 0
          · subst r
            rw [ite_eq_left rfl, P_zero]
            exact reserve k a b even ord.1 ord.2 (by omega)
          · rw [ite_eq_right z]
            exact P_hooks k r even _ _ (singleton_sorted _) (singleton_sorted _)
        · rw [ite_eq_right e, ite_eq_right (show ¬(u = 0 ∧ v = 0 ∧ r = 0) by omega)]
    · rename_i ord
      have h : a = u ∨ b = v := by omega
      rcases h with rfl|rfl
      · rw [P_left, Int.cast_zero]
      · rw [P_right, Int.cast_zero]

private theorem two_after (k r : ℕ) (even : Even k) (eq : k+r ≤ 7)
    (a b : Vec 2) (ha : StrictAnti a) (hb : StrictAnti b)
    (ok : (r = 1 ∧ (k+r = 3 ∨ k+r = 7)) ∨ (r = 3 ∧ k+r = 7) ∨
      (0 < a 1 ∧ 0 < b 1 ∧ r ≤ 2 ∧ k+r ≤ 6)) : 0 ≤ P 1 k r 2 a b := by
  by_cases wt : weight a b = 1+1+k+r
  · simp only [weight, Fin.sum_univ_two] at wt
    have w : a 0+b 0+a 1+b 1 = k+r := by omega
    have lo := low_layers ⟨a 0,by omega⟩ ⟨b 0,by omega⟩ ⟨a 1,by omega⟩ ⟨b 1,by omega⟩
    have f : 0 ≤ floorAt r (a 0) (b 0) (a 1) (b 1) := by
      rcases ok with ⟨rfl,s⟩|⟨rfl,s⟩|⟨u,v,z,h⟩
      · exact lo.1 (by dsimp; omega)
      · exact lo.2.1 (by dsimp; omega)
      · have v' := lo.2.2 u v (w.trans_le h)
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl
        · rw [floorAt, barrier_interior _ _ _ _ u v]
        · exact v'.1
        · exact v'.2
    have h := floor_bound k r even _ _ _ _ (ha (show (0:Fin 2)<1 by decide)).le
      (hb (show (0:Fin 2)<1 by decide)).le w
    rw [← vector₂ a, ← vector₂ b] at h
    exact le_trans (by exact_mod_cast f) h
  · rw [P_wrong _ _ _ _ _ wt]

private theorem inside_after (k r : ℕ) (even : Even k) (small : k+r ≤ 7)
    (bound : r ≤ 3) (d : ℕ) : Good (P 1 k r) (d+3) := by
  induction r generalizing d with
  | zero => rw [P_zero]; exact planted_inside _ _
  | succ r ih =>
    intro a b ha hb
    rw [P_succ]
    apply promote (ih (by omega) (by omega) d) _ _ _ ha hb
    intro u v hu hv x y
    cases d with
    | zero =>
      exact two_after k r even (by omega) _ _ hu hv (.inr (.inr ⟨x 1,y 1,by omega,by omega⟩))
    | succ d => exact ih (by omega) (by omega) d u v hu hv

theorem repaired (k r : ℕ) (which : (k = 2 ∧ r = 1) ∨ (k = 4 ∧ r = 3) ∨ (k = 6 ∧ r = 1)) :
    SchurPositive (pad (broom 2 k) r) := by
  have even : Even k := Nat.even_iff.mpr (by omega)
  apply (P_safe (t := 1)).mpr
  intro d
  match d with
  | 0 => exact P_empty _ _ _
  | 1 => exact P_hooks k r even
  | 2 => exact fun a b ha hb => two_after k r even (by omega) _ _ ha hb (by omega)
  | d+3 => exact inside_after k r even (by omega) (by omega) d

/-- A negative square after adding two leaves to the four-leaf case. -/
theorem still_negative : P 1 4 2 2 ![3,2] ![1,0] = -2 := by
  have first : qval 1 3 2 1 0 0 = -4 := by
    change J 1 1 0 = _
    exact J₃base
  have second : qval 1 4 3 1 0 0 = 2 := by
    change J 1 2 0 = _
    rw [Jbase 1, J₃base, Hstep 1 1 0, H₄row, (H₃ 0).2, linear]
    norm_num
  have next : qval 1 4 2 1 1 0 = -4 := by
    rw [q_step _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    norm_num [first, left_wall, right_wall]
  rw [P_succ, q_act _ 3 1 2 0 (by decide) (by decide)]
  norm_num only [P_left,P_right, show 2-1 = 1 by rfl, show 3-1 = 2 by rfl, Nat.sub_self,
    Nat.not_lt_zero, Nat.zero_lt_succ, Nat.succ_ne_zero, false_and, ite_false, ite_true, add_zero,zero_add]
  rw [P_succ, q_act _ 3 1 1 0 (by decide) (by decide), P_zero]
  unfold qval at next second
  have wall : C 1 4 2 ![3,1] ![0,0] = 0 := right_wall 1 4 3 1 0
  norm_num [next, second, wall]

theorem padded_criterion (k r : ℕ) :
    SchurPositive (pad (broom 2 k) r) ↔ k ≤ 1 ∨
      Even k ∧ (8 ≤ k ∨ ((k = 2 ∨ k = 6) ∧ 1 ≤ r) ∨ (k = 4 ∧ 3 ≤ r)) := by
  constructor
  · intro pos
    by_cases one : k ≤ 1
    · exact Or.inl one
    by_cases e : Even k
    · refine Or.inr ⟨e,?_⟩
      by_cases z : r = 0
      · subst r
        rw [pad_zero, criterion _ _ (by decide)] at pos
        omega
      have z' : ¬ (k = 4 ∧ r ≤ 2) := by
        rintro ⟨rfl,h⟩
        have p := (P_safe (t := 1)).mp (pad_mono _ h pos) 2 ![3,2] ![1,0]
          (double_sorted (by decide)) (double_sorted (by decide))
        rw [still_negative] at p
        norm_num at p
      rw [Nat.even_iff] at e
      omega
    · have o : Odd k := Nat.not_even_iff_odd.mp e
      exact (permanent_bad 0 k r o (by rw [Nat.odd_iff] at o; omega) pos).elim
  · rintro (h|⟨e,h|⟨h|h,b⟩|⟨h,b⟩⟩)
    · exact pad_pos _ _ (positive _ _ (by decide) (.inl h))
    · exact pad_pos _ _ (positive _ _ (by decide) (.inr (.inr ⟨rfl,e,h⟩)))
    · exact pad_mono _ b (repaired _ _ (by omega))
    · exact pad_mono _ b (repaired _ _ (by omega))
    · exact pad_mono _ b (repaired _ _ (by omega))

end Bonsai.Brooms
