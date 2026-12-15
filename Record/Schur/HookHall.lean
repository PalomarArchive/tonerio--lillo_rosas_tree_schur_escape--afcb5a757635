module

public import Record.Schur.Hall

@[expose] public section

/-! The assignment formula is the iterated Hall adjoint applied to the
Giambelli matrix. Complete and elementary assignments use separate slots;
a shifted entry records how much degree has already been consumed. -/
noncomputable section
namespace Bonsai.JT
open MvPolynomial Finset Moves
variable {d : ℕ}

def core (a b x y : ℕ) :=
  ∑ u ∈ range (a+1), part H u x * part E (b+1+(a-u)) y

def slot (a b x y : ℕ) := C ((-1:ℚ)^(b+1+y)) * core a b x y

theorem sign_shift (b y : ℕ) {k : ℕ} (hk : 0 < k) :
    (-1:ℚ)^(k-1)*(-1)^(b+1+(y+k)) = -((-1)^(b+1+y)) := by
  rw [← pow_add,show k-1+(b+1+(y+k)) = (b+1+y)+2*(k-1)+1 by omega,
    pow_succ,pow_add,pow_mul]; norm_num

theorem d_slot (a b x y : ℕ) {k : ℕ} (hk : 0 < k) :
    delta k (slot a b x y) = slot a b (x+k) y + C ((-1:ℚ)^(k-1)) * slot a b x (y+k) := by
  have e : delta k (core a b x y) = core a b (x+k) y - core a b x (y+k) := by
    unfold core
    rw [d_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [d_mul,(d_part hk _ _).1,(d_part hk _ _).2,mul_neg,sub_eq_add_neg]
  rw [slot,d_left,e,slot,slot,← mul_assoc (C _),← map_mul,sign_shift b y hk,map_neg]
  ring

theorem eps_slot (a b x y : ℕ) : eps (slot a b x y) = hook a b x y := by
  have e : eps (core a b x y) = if x ≤ a then (if y = b+1+(a-x) then 1 else 0) else 0 := by
    rw [core,map_sum]
    simp only [map_mul,(eps_part _ _).1,(eps_part _ _).2,ite_mul,one_mul,zero_mul]
    simp only [sum_ite_eq,mem_range,Nat.lt_succ_iff]
  have ec (c : ℚ) : eps (C c) = c := eval_C _
  rw [slot,map_mul,ec,e,hook]
  by_cases h : x ≤ a
  · by_cases he : y = b+1+(a-x)
    · subst y
      rw [show b+1+(b+1+(a-x)) = 2*(b+1)+(a-x) by omega,pow_add,pow_mul]
      norm_num [h]
    · simp [he]
  · simp [h]

/-- Product rule in the form of one selected factor times the unselected product. -/
theorem d_prod {ι : Type} [DecidableEq ι] (k : ℕ) (s : Finset ι) (f : ι → Sym) :
    delta k (∏ i ∈ s, f i) = ∑ j ∈ s, delta k (f j) * ∏ i ∈ s.erase j, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,d_mul,ih,sum_insert ha,erase_insert ha,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have ne : j ≠ a := by rintro rfl; exact ha hj
    rw [erase_insert_of_ne ne.symm,prod_insert (by simp [ha])]
    ring

def Hslot (s : Degrees d) (i : Fin d) (k : ℕ) : Degrees d := (raise s.1 i k,s.2)
def Eslot (s : Degrees d) (i : Fin d) (k : ℕ) : Degrees d := (s.1,raise s.2 i k)

def mat (a b : Fin d → ℕ) (s : Degrees d) := Matrix.of fun i j => slot (a i) (b j) (s.1 i) (s.2 j)

def term (a b : Fin d → ℕ) (s : Degrees d) (σ : Equiv.Perm (Fin d)) :=
  ∏ i, mat a b s (σ i) i

theorem d_term (a b : Fin d → ℕ) (s : Degrees d) (σ : Equiv.Perm (Fin d)) {k : ℕ} (hk : 0 < k) :
    delta k (term a b s σ) = ∑ j, (term a b (Hslot s j k) σ +
      C ((-1:ℚ)^(k-1))*term a b (Eslot s j k) σ) := by
  rw [sum_add_distrib,← Equiv.sum_comp σ (fun j => term a b (Hslot s j k) σ),← sum_add_distrib]
  unfold term
  rw [d_prod]
  apply sum_congr rfl
  intro j _
  rw [← mul_prod_erase univ (fun i => mat a b (Hslot s (σ j) k) (σ i) i) (mem_univ j),
      ← mul_prod_erase univ (fun i => mat a b (Eslot s j k) (σ i) i) (mem_univ j)]
  have u : (∏ i ∈ univ.erase j, mat a b (Hslot s (σ j) k) (σ i) i) =
      ∏ i ∈ univ.erase j, mat a b s (σ i) i := by
    apply prod_congr rfl
    intro i hi
    simp [mat,Hslot,raise,(mem_erase.mp hi).1]
  have v : (∏ i ∈ univ.erase j, mat a b (Eslot s j k) (σ i) i) =
      ∏ i ∈ univ.erase j, mat a b s (σ i) i := by
    apply prod_congr rfl
    intro i hi
    simp [mat,Eslot,raise,(mem_erase.mp hi).1]
  rw [u,v]
  simp only [mat,Matrix.of_apply,d_slot _ _ _ _ hk,Hslot,Eslot,raise,ite_true]
  ring

def gi (a b : Fin d → ℕ) (s : Degrees d) := (mat a b s).det

theorem d_gi (a b : Fin d → ℕ) (s : Degrees d) {k : ℕ} (hk : 0 < k) :
    delta k (gi a b s) = ∑ j, (gi a b (Hslot s j k) + C ((-1:ℚ)^(k-1))*gi a b (Eslot s j k)) := by
  have e (v : Degrees d) : gi a b v =
      ∑ σ : Equiv.Perm (Fin d), C ((σ.sign.val:ℤ):ℚ)*term a b v σ := by
    simp only [gi,Matrix.det_apply',map_intCast,term]
  simp only [e,d_sum,d_left,d_term a b s _ hk,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro σ _
  ring

theorem eps_gi (a b : Fin d → ℕ) (s : Degrees d) : eps (gi a b s) = minor a b s := by
  rw [gi,RingHom.map_det]
  congr 1
  ext i j
  simp [mat,eps_slot]

theorem hall_gi (a b : Fin d → ℕ) (μ : List ℕ) (hp : ∀ j ∈ μ, 0 < j) (s : Degrees d) :
    hall μ (gi a b s) = distribute μ (fun t => minor a b (s+t)) := by
  induction μ generalizing s with
  | nil => change eps (gi a b s) = minor a b (s+0); rw [eps_gi,add_zero]
  | cons k μ ih =>
    have hk := hp k (by simp)
    have hm : ∀ j ∈ μ, 0 < j := fun j hj => hp j (List.mem_cons_of_mem _ hj)
    rw [hall,d_gi a b s hk,hall_sum,distribute,dist_sum]
    apply sum_congr rfl
    intro i _
    rw [hall_add,hall_scalar,ih hm,ih hm,dist_add,dist_mul]
    have left (t : Degrees d) : Hslot s i k + t = s + (raise t.1 i k, t.2) := by
      ext j <;> simp [Hslot,raise,add_assoc,add_comm,add_left_comm]
    have right (t : Degrees d) : Eslot s i k + t = s + (t.1,raise t.2 i k) := by
      ext j <;> simp [Eslot,raise,add_assoc,add_comm,add_left_comm]
    simp only [left,right]

theorem character_gi (l μ : List ℕ) (hp : ∀ j ∈ μ, 0 < j) :
    character l μ = hall μ (gi (arms (rank l) l) (legs (rank l) l) 0) := by
  rw [hall_gi _ _ μ hp]
  simp only [zero_add]
  rfl
end Bonsai.JT
