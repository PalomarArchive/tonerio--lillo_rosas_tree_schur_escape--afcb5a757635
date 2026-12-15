module

public import Record.Broom.Columns

/-!
A small subsolution on the rank-two lattice replaces a full warm-up layer.
Its support has total coordinate sum at most six. It is a lower bound, not a
list of asserted coefficients. All four-neighbour inequalities, the boundary,
and the induction identifying the bound with the actual coefficients are
checked here. In particular the lower bound is zero if both inner coordinates
are positive, which is exactly the boundary exposed to rank three.
-/

@[expose] public section
namespace Bonsai.Brooms

def rim : ℕ → ℕ → ℤ
  | 1,1 => -3
  | 1,2 => 4
  | 1,3 => -2
  | 1,5 => -1
  | 2,1 => -4
  | 2,2 => 15
  | 3,1 => 2
  | 4,1 => 4
  | _,_ => 0

def barrier (a b u v : ℕ) : ℤ :=
  if 6 < a+b+u+v then 0 else
  match a,b,u,v with
  | _,_,0,0 => rim a b
  | 1,2,0,1 => 4
  | 1,3,0,1 => 2
  | 1,4,0,1 => 2
  | 2,1,1,0 => -4
  | 3,1,1,0 => -2
  | 3,1,2,0 => -2
  | 4,1,1,0 => 2
  | 2,2,1,0 => 4
  | 3,2,1,0 => 2
  | _,_,_,_ => 0

def neighbours (a b u v : ℕ) : ℤ :=
  barrier (a-1) b u v + (if 0 < u then barrier a b (u-1) v else 0) +
    (barrier a (b-1) u v + if 0 < v then barrier a b u (v-1) else 0)

set_option maxHeartbeats 12000000 in
private theorem finite_barrier :
    ∀ a b u v : Fin 8, u < a → v < b → 0 < u.val+v.val →
      barrier a b u v ≤ neighbours a b u v := by decide +kernel

theorem subsolution (a b u v : ℕ) (ha : u < a) (hb : v < b) (p : 0 < u+v) :
    barrier a b u v ≤ neighbours a b u v := by
  by_cases h : a+b+u+v ≤ 7
  · exact finite_barrier ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨u,by omega⟩ ⟨v,by omega⟩ ha hb p
  · have z (w x y t : ℕ) (g : 6 < w+x+y+t) : barrier w x y t = 0 := by
      unfold barrier; rw [ite_eq_left g]
    rw [neighbours, z _ _ _ _ (by omega), z _ _ _ _ (by omega), z _ _ _ _ (by omega),
      z _ _ _ _ (by omega), z _ _ _ _ (by omega)]
    simp

theorem barrier_wall (a b u v : ℕ) (h : a = u ∨ b = v) : barrier a b u v = 0 := by
  unfold barrier
  split
  · rfl
  · split <;> first | rfl | omega | (unfold rim; split <;> first | rfl | omega)

theorem barrier_interior (a b u v : ℕ) (hu : 0 < u) (hv : 0 < v) : barrier a b u v = 0 := by
  unfold barrier
  split
  · rfl
  · split <;> first | rfl | omega

private theorem J₄ : J 1 2 0 = 2 := by
  rw [Jbase 1, J₃base, Hstep 1 1 0, H₄row, (H₃ 0).2, linear]
  norm_num

private theorem J₅ : J 1 3 0 = 22 := by
  rw [Jbase 2, J₄, Hstep 1 2 0, Hrow 1 2, Hstep 1 1 0, H₄row, (H₃ 0).2]
  norm_num

private theorem J₃one : J 1 1 1 = 15 := by
  rw [Jmore 0 0, J₃base, J₂o 0, (H₃ 1).1]
  norm_num

theorem rim_bound (a b : ℕ) : (rim (a+1) (b+1) : ℚ) ≤ J 1 a b := by
  match a with
  | 0 =>
    obtain ⟨r,rfl|rfl⟩ := split_two b
    · rw [J₂e]
      by_cases h : 3 ≤ r
      · have e : rim (0+1) (2*r+1) = 0 := by unfold rim; split <;> first | rfl | omega
        rw [e, Int.cast_zero]
        exact sub_nonneg.mpr (by exact_mod_cast h)
      · have t : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases t with rfl|rfl|rfl <;> norm_num [rim]
    · rw [J₂o]
      cases r with
      | zero => norm_num [rim]
      | succ r =>
        have e : rim (0+1) (2*(r+1)+1+1) = 0 := by unfold rim; split <;> first | rfl | omega
        rw [e, Int.cast_zero]
        positivity
  | 1 =>
    match b with
    | 0 => rw [J₃base]; norm_num [rim]
    | 1 => rw [J₃one]; norm_num [rim]
    | b+2 => simpa [rim] using J₃side (b+1)
  | 2 =>
    cases b with
    | zero => rw [J₄]; norm_num [rim]
    | succ b => simpa [rim] using long_J 0 (b+1)
  | 3 =>
    cases b with
    | zero => rw [J₅]; norm_num [rim]
    | succ b => simpa [rim] using long_J 1 (b+1)
  | a+4 => simpa [rim] using long_J (a+2) b

theorem barrier_base (a b : ℕ) : (barrier (a+1) (b+1) 0 0 : ℚ) ≤ J 1 a b := by
  unfold barrier
  split
  · rename_i h
    rw [Int.cast_zero]
    by_cases t : 8 ≤ a+b+2
    · exact elbow_high a b t
    have e : rim (a+1) (b+1) = 0 := by unfold rim; split <;> first | rfl | omega
    simpa only [e, Int.cast_zero] using rim_bound a b
  · exact rim_bound a b

/-- Domination of the barrier for all layers, including odd ones. -/
theorem barrier_bound (k a b u v : ℕ) (ha : u ≤ a) (hb : v ≤ b) (w : a+b+u+v = k) :
    (barrier a b u v : ℚ) ≤ qval 1 k a b u v := by
  induction k generalizing a b u v with
  | zero =>
    have ea : a = u := by omega
    rw [barrier_wall _ _ _ _ (.inl ea), ea, left_wall, Int.cast_zero]
  | succ k ih =>
    rcases ha.eq_or_lt with rfl|ha
    · rw [barrier_wall _ _ _ _ (.inl rfl), left_wall, Int.cast_zero]
    rcases hb.eq_or_lt with rfl|hb
    · rw [barrier_wall _ _ _ _ (.inr rfl), right_wall, Int.cast_zero]
    by_cases h : u = 0 ∧ v = 0
    · obtain ⟨rfl,rfl⟩ := h
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      have q := barrier_base a b
      rw [J, show a+b+2 = k+1 by omega, Nat.add_comm 1 a] at q
      exact q
    · have ss : (barrier a b u v : ℚ) ≤ (neighbours a b u v : ℚ) := by
        exact_mod_cast subsolution a b u v ha hb (by omega)
      refine ss.trans ?_
      rw [q_step _ _ _ _ _ _ ha hb (by omega),
        ite_eq_right (show ¬ (v = 0 ∧ u < 1 ∧ 1 ≤ a) by omega), mul_zero, zero_add,
        ite_eq_right h, add_zero, neighbours]
      push_cast
      refine add_le_add (add_le_add (ih _ _ _ _ (by omega) hb.le (by omega)) ?_)
        (add_le_add (ih _ _ _ _ ha.le (by omega) (by omega)) ?_)
      · split
        · exact ih _ _ _ _ (by omega) hb.le (by omega)
        · exact le_rfl
      · split
        · exact ih _ _ _ _ ha.le (by omega) (by omega)
        · exact le_rfl

end Bonsai.Brooms
