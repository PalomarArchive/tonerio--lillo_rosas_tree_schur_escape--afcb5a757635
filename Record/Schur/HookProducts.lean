module

public import Record.Schur.Rim
public import Record.Union

@[expose] public section

/-! Leading hooks multiply on disjoint union. The second factor need only have
nonnegative hooks, not a nonnegative full spectrum. Thus a negative **first**
nonzero hook cannot be repaired by any such forest, no matter how large. -/
noncomputable section
namespace Bonsai.HookProduct
open Moves Stem
variable {h : ℕ}

/-- Signed assignment of whole parts to one complete and one elementary slot.
Keep only the complete degree. -/
def paint : List ℕ → (ℕ → ℚ) → ℚ
  | [], f => f 0
  | k::μ, f => paint μ (fun i => f (i+k) + (-1:ℚ)^(k-1)*f i)

theorem paint_congr (μ : List ℕ) {f g : ℕ → ℚ} (e : ∀ i ≤ μ.sum, f i = g i) :
    paint μ f = paint μ g := by
  induction μ generalizing f g with
  | nil => exact e 0 le_rfl
  | cons k μ ih =>
    rw [paint,paint]
    rw [List.sum_cons] at e
    apply ih
    intro i hi
    rw [e (i+k) (by omega),e i (by omega)]

theorem paint_add (μ : List ℕ) (f g : ℕ → ℚ) :
    paint μ (fun i => f i + g i) = paint μ f + paint μ g := by
  induction μ generalizing f g with
  | nil => rfl
  | cons k μ ih =>
    rw [paint,paint,paint,← ih];congr 1;funext i;ring

theorem paint_mul (μ : List ℕ) (x : ℚ) (f : ℕ → ℚ) :
    paint μ (fun i => x * f i) = x * paint μ f := by
  induction μ generalizing f with
  | nil => rfl
  | cons k μ ih => rw [paint,paint,← ih];congr 1;funext i;ring

theorem paint_dist (μ : List ℕ) (f : Degrees 1 → ℚ) :
    distribute μ f = paint μ (fun i => f (![i],![μ.sum-i])) := by
  induction μ generalizing f with
  | nil =>
    rw [distribute,paint,List.sum_nil,Nat.sub_zero]
    have e : (0 : Vec 1) = ![0] := by funext i;fin_cases i;rfl
    rw [e]
  | cons k μ ih =>
    rw [distribute,ih,paint,List.sum_cons]
    apply paint_congr
    intro i hi
    have u (j : ℕ) : raise ![j] 0 k = ![j+k] := by funext x;fin_cases x;simp [raise]
    rw [Fin.sum_univ_one,u,u,show k+μ.sum-(i+k) = μ.sum-i by omega,
        show k+μ.sum-i = μ.sum-i+k by omega]

theorem paint_order (f : ℕ → ℚ) : Invariant (fun μ => paint μ f) := by
  have e (μ : List ℕ) : paint μ f = distribute μ (fun s : Degrees 1 => f (s.1 0)) := by
    rw [paint_dist];rfl
  exact fun l m p => (e _).trans ((cycle_order _ l m p).trans (e _).symm)

theorem paint_append (μ ν : List ℕ) (f : ℕ → ℚ) :
    paint (μ++ν) f = paint μ (fun x => paint ν (fun y => f (x+y))) := by
  induction μ generalizing f with
  | nil => simp [paint]
  | cons k μ ih =>
    rw [List.cons_append,paint,ih,paint]
    congr 1
    funext x
    rw [paint_add,paint_mul]
    simp only [add_right_comm x k]

def integrate (F : Forest h) (f : ℕ → ℚ) := R F (fun μ => paint μ f)

theorem int_add (F : Forest h) (f g : ℕ → ℚ) :
    integrate F (fun x => f x + g x) = integrate F f + integrate F g := by
  simp only [integrate,paint_add,R_add]

theorem int_mul (F : Forest h) (x : ℚ) (f : ℕ → ℚ) :
    integrate F (fun i => x*f i) = x*integrate F f := by simp only [integrate,paint_mul,R_mul]

theorem int_zero (F : Forest h) : integrate F (fun _ => 0) = 0 := by
  simpa using int_mul F 0 (fun _ => 0)

theorem interchange (μ : List ℕ) (F : Forest h) (f : List ℕ → ℕ → ℚ) :
    R F (fun ν => paint μ (f ν)) = paint μ (fun x => R F (fun ν => f ν x)) := by
  induction μ generalizing f with
  | nil => rfl
  | cons k μ ih =>
    simp only [paint]
    rw [ih]
    simp only [R_add,R_mul]

theorem int_union (A B : Forest h) (f : ℕ → ℚ) :
    integrate (A+B) f = integrate A (fun i => integrate B (fun j => f (i+j))) := by
  unfold integrate
  rw [join_record A B _ (paint_order f)]
  apply R_congr
  intro μ _
  simp only [paint_append]
  exact interchange μ B (fun ν x => paint ν fun y => f (x+y))

def test (a x : ℕ) : ℚ := if x ≤ a then (-1)^(a-x) else 0

def coef (F : Forest h) (i : ℕ) := schur F ((i+1)::List.replicate (size F-(i+1)) 1)

theorem same_total (F : Forest h) {f g : List ℕ → ℚ}
    (e : ∀ μ, μ.sum = size F → (∀ k ∈ μ, 0 < k) → f μ = g μ) : R F f = R F g := by
  apply mul_left_cancel₀ (show ((size F).factorial : ℚ) ≠ 0 by positivity)
  unfold R
  rw [← scale_words,← scale_words]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro μ hm
  obtain ⟨he,_,hp⟩ := (words_spec F).2 μ hm
  exact e μ he hp

theorem hook_eval (F : Forest h) {a : ℕ} (ha : a < size F) : integrate F (test a) = coef F a := by
  rw [coef,row_witness,spectrum]
  apply same_total
  intro μ hμ _
  rw [χ,paint_dist]
  apply paint_congr
  intro i hi
  simp only [test,minor,Matrix.det_fin_one, Matrix.of_apply,Matrix.cons_val_zero,hook]
  have e : i ≤ a ∧ μ.sum-i = size F-(a+1)+1+(a-i) ↔ i ≤ a := by omega
  simp only [e]

/-- The first possible hook is characterized by evaluating every finitely
supported test below that degree, not just a single alternant. -/
def Leading (F : Forest h) (a : ℕ) (x : ℚ) : Prop :=
  ∀ f : ℕ → ℚ, (∀ j, a < j → f j = 0) → integrate F f = x * f a

theorem vanish (F : Forest h) (a : ℕ) (low : ∀ i < a, integrate F (test i) = 0)
    (f : ℕ → ℚ) (cut : ∀ j, a ≤ j → f j = 0) : integrate F f = 0 := by
  induction a generalizing f with
  | zero => rw [show f = fun _ => 0 from funext fun i => cut i (Nat.zero_le _),int_zero]
  | succ a ih =>
    let g := fun i => f i + (-f a)*test a i
    have e : integrate F g = 0 := by
      apply ih (fun i hi => low i (by omega))
      intro j hj
      unfold g test
      by_cases t : j=a
      · subst j;simp
      · rw [cut j (by omega),ite_eq_right (by omega)];ring
    unfold g at e
    rw [int_add,int_mul,low _ (by omega)] at e
    simpa using e

theorem leading_of (F : Forest h) {a : ℕ} (ha : a < size F) (low : ∀ i < a, coef F i = 0) :
    Leading F a (coef F a) := by
  intro f cut
  let g := fun i => f i + (-f a)*test a i
  have e : integrate F g = 0 := by
    apply vanish F a (fun i hi => (hook_eval F (hi.trans ha)).trans (low i hi))
    intro j hj
    unfold g test
    by_cases t : j=a
    · subst j;simp
    · rw [cut j (by omega),ite_eq_right (by omega)];ring
  unfold g at e
  rw [int_add,int_mul,hook_eval F ha] at e
  linarith

theorem Leading.value {F : Forest h} {a : ℕ} {c : ℚ} (e : Leading F a c) (ha : a < size F) :
    coef F a = c := by
  rw [← hook_eval F ha,e (test a) (fun j hj => by simp [test,not_le.mpr hj])]
  simp [test]

theorem Leading.join {A B : Forest h} {a b : ℕ} {x y : ℚ} (l : Leading A a x) (r : Leading B b y) :
    Leading (A+B) (a+b) (x*y) := by
  intro f cut
  rw [int_union,l]
  · rw [r (fun j => f (a+j)) (fun j hj => cut _ (by omega)),mul_assoc]
  · intro i hi
    rw [r (fun j => f (i+j)) (fun j hj => cut _ (by omega)),cut _ (by omega),mul_zero]

def HooksOK (F : Forest h) : Prop := ∀ i < size F, 0 ≤ coef F i

theorem ok_hooks (F : Forest h) (p : SchurPositive F) : HooksOK F := by
  intro i hi
  apply p
  have := Harmonic.hook_partition i (size F-(i+1))
  rwa [Nat.add_sub_of_le hi] at this

theorem paint_top (μ : List ℕ) (hp : ∀ k ∈ μ, 0 < k) :
    paint μ (fun i => if i = μ.sum then 1 else 0) = 1 := by
  induction μ with
  | nil => simp [paint]
  | cons k μ ih =>
    have hk := hp k (by simp)
    rw [paint,List.sum_cons]
    refine Eq.trans ?_ (ih (fun j hj => hp _ (List.mem_cons_of_mem _ hj)))
    apply paint_congr
    intro i hi
    simp only [show i+k=k+μ.sum ↔ i=μ.sum by omega,ite_eq_right (show i≠k+μ.sum by omega),mul_zero,add_zero]

theorem some_leading (F : Forest h) (ok : HooksOK F) :
    ∃ b ≤ size F, ∃ y : ℚ, 0 < y ∧ Leading F b y := by
  by_cases z : size F = 0
  · exact ⟨0,by omega,1,by norm_num,fun f _ => by simp [integrate,R,z,law,paint]⟩
  have nz : ∃ i, i < size F ∧ coef F i ≠ 0 := by
    by_contra! hn
    have u : integrate F (fun i => if i = size F then 1 else 0) = 1 := by
      trans R F (fun _ => 1)
      · apply same_total
        intro μ e hp
        rw [← e];exact paint_top μ hp
      · exact mass_one _
    -- The last hook test is a signed alternating kernel. Add the preceding one
    -- to get the top complete degree (with the singleton order separate).
    have h : integrate F (fun i => if i = size F then 1 else 0) = 0 := by
      have all : ∀ n < size F, integrate F (test n) = 0 :=
        fun i hi => (hook_eval F hi).trans (hn i hi)
      have t : integrate F (test (size F)) = 0 := by
        trans R F (fun _ => 0)
        · apply same_total
          intro μ he hp
          rw [← he]
          obtain ⟨a,as,rfl⟩ := List.exists_cons_of_ne_nil (show μ ≠ [] by rintro rfl;simp at he;omega)
          rw [paint]
          trans paint as (fun _ => 0)
          · apply paint_congr
            intro j hj
            have ha := hp a (by simp)
            rw [List.sum_cons,test,test,ite_eq_left (by omega),ite_eq_left (by omega),
              show a+as.sum-(j+a) = as.sum-j by omega,
              show a+as.sum-j = (as.sum-j)+a by omega,pow_add]
            obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
            rw [Nat.succ_sub_one,pow_succ]
            linear_combination -(-1:ℚ)^(as.sum-j)*Harmonic.sign_sq u
          · simpa using paint_mul as 0 (fun _ => 0)
        · exact R_zero _
      apply vanish F (size F+1)
      · intro i hi
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|lt
        · rw [e,t]
        · exact all i lt
      · intro j hj;rw [ite_eq_right (by omega)]
    exact one_ne_zero (u.symm.trans h)
  let b := Nat.find nz
  have hb : b < size F ∧ coef F b ≠ 0 := Nat.find_spec nz
  exact ⟨b,hb.1.le,coef F b,lt_of_le_of_ne (ok _ hb.1) hb.2.symm,
    leading_of F hb.1 (fun i hi => by
      by_contra h; exact (Nat.find_min nz hi) ⟨hi.trans hb.1,h⟩)⟩

theorem no_repair {F G : Forest h} {a : ℕ} (ha : a < size F)
    (low : ∀ i < a, coef F i = 0) (bad : coef F a < 0) (good : HooksOK G) :
    ¬HooksOK (F+G) := by
  obtain ⟨b,hb,y,hy,e⟩ := some_leading G good
  have eq := (leading_of F ha low).join e
  have lt : a+b < size (F+G) := by rw [size_add];omega
  intro ok
  exact (mul_neg_of_neg_of_pos bad hy).not_ge ((eq.value lt) ▸ ok _ lt)
end Bonsai.HookProduct
