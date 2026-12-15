module

public import Record.Schur.HeightBlocker
public import Record.Results

@[expose] public section

/-! A one-box transfer which retains arbitrary nonnegative lower bounds on
downward-closed windows. Instead of assuming a branching theorem, lower a
single beta-site by the Hall derivation and discard collisions. -/
noncomputable section
namespace Bonsai.JT
open Finset Matrix Moves
variable {N n h : ℕ} {l : List ℕ}

theorem sum_rows (l : List ℕ) (b : l.length ≤ N) : ∑ i : Fin N, row l i = l.sum := by
  induction N generalizing l with
  | zero =>
    have z : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l;simp
  | succ N ih =>
    cases l with
    | nil => simp [row]
    | cons a l =>
      rw [Fin.sum_univ_succ,List.sum_cons]
      simp only [List.length_cons] at b
      simp only [Fin.val_zero,Fin.val_succ,show row (a::l) 0 = a by rfl,
        show ∀ i, row (a::l) (i+1) = row l i from by intro i;simp [row]]
      rw [ih l (by omega)]

theorem beta_sum (p : PartitionOf n l) (b : n ≤ N) :
    ∑ i, beta N l i = (∑ i, base N i) + n := by
  have e := Equiv.sum_comp (Fin.revPerm (n:=N)) (fun i => row l i)
  rw [sum_rows _ ((length_bound p).trans b),p.1] at e
  simp only [beta,base,sum_add_distrib,Fin.revPerm_apply] at e ⊢
  rw [e,add_comm]

def dec (v : State N) (i j : Fin N) := v j - if j=i then 1 else 0

def corner (v : State N) (i : Fin N) : Sym := if v i = 0 then 0 else wedge (dec v i)

theorem delta_corner (v : State N) : delta 1 (wedge v) = ∑ i, corner v i := by
  let A := kernel v (base N)
  let B : Matrix (Fin N) (Fin N) Sym := Matrix.of fun i j => part H (v i) (j.val+1)
  rw [wedge,d_bracket _ _ (by decide : 0 < 1)]
  trans ∑ j, (A.updateCol j (fun i => B i j)).det
  · apply sum_congr rfl
    intro j _
    apply congrArg Matrix.det
    apply Matrix.ext
    intro i k
    by_cases e : k = j <;> simp [e,A,B,kernel,base,raise]
  rw [← rows_cols]
  apply sum_congr rfl
  intro i _
  rw [corner]
  split
  · rename_i h
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j;simp [B,h,part]
  · rename_i h
    apply congrArg Matrix.det
    apply Matrix.ext
    intro a b
    by_cases e : a=i
    · subst a
      simp only [updateRow_self,B,kernel,Matrix.of_apply,dec,ite_true,base,part]
      split_ifs <;> first | rfl | congr 1;omega
    · simp [A,updateRow_apply,kernel,dec,e]

theorem dec_strict {v : State N} (hv : StrictMono v) (i : Fin N) (inj : Function.Injective (dec v i)) :
    StrictMono (dec v i) := by
  intro x y lt
  apply lt_of_le_of_ne _ (fun e => lt.ne (inj e))
  have := hv lt
  unfold dec;split_ifs <;> omega

theorem corner_shape {v : State N}
    (weight : (∑ i, v i) = (∑ i, base N i)+(n+1)) (i : Fin N) (pos : 0 < v i)
    (ho : StrictMono (dec v i)) : ∃ r ∈ diagrams n, beta N r = dec v i := by
  apply of_mono ho
  have e : (∑ j, dec v i j)+1 = ∑ j, v j := by
    calc
      _ = (∑ j, dec v i j) + ∑ j : Fin N, (if j=i then 1 else 0 : ℕ) := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        apply Nat.sub_add_cancel
        split
        · subst j;exact pos
        · exact Nat.zero_le _
  omega

theorem has_corner (p : PartitionOf (n+1) l) :
    ∃ i : Fin (n+1), 0 < beta (n+1) l i ∧ StrictMono (dec (beta (n+1) l) i) := by
  let v := beta (n+1) l
  have hv := beta_mono p (n+1)
  have low : ∀ i, i.val ≤ v i := start_le hv
  let s := univ.filter fun i : Fin (n+1) => i.val < v i
  have ne : s.Nonempty := by
    by_contra no
    have e : v = base (n+1) := by
      funext i
      exact le_antisymm (not_lt.mp fun h => no ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (low i)
    have b := beta_sum p le_rfl
    rw [show beta (n+1) l = _ from e] at b;omega
  let i := s.min' ne
  have hi : i.val < v i := (mem_filter.mp (min'_mem _ ne)).2
  refine ⟨i,by change 0 < v i;omega,?_⟩
  intro a b hab
  have hab' : v a < v b := hv hab
  change dec v i a < dec v i b
  by_cases e : b=i
  · subst b
    have bnd : v a ≤ a.val := not_lt.mp fun h =>
      hab.not_ge (s.min'_le a (mem_filter.mpr ⟨mem_univ _,h⟩))
    simp only [dec,ite_eq_right hab.ne,ite_true];omega
  · simp only [dec,ite_eq_right e,Nat.sub_zero];split <;> omega

def Window (F : Forest h) (good : List ℕ → Prop) (c : ℚ) :=
  ∀ l, PartitionOf (size F) l → good l → c ≤ schur F l

def Downward (good : List ℕ → Prop) :=
  ∀ l r, (∀ i, row r i ≤ row l i) → good l → good r

def scalar (F : Forest h) (v : Sym) := R F (fun μ => hall μ v)

theorem corner_value (F : Forest h) (g : List ℕ → Prop) (cg : Downward g) (c : ℚ)
    (win : Window F g c) (p : PartitionOf (size F+1) l) (gl : g l)
    (i : Fin (size F+1)) (pos : 0 < beta (size F+1) l i)
    (ord : StrictMono (dec (beta (size F+1) l) i)) :
    c ≤ scalar F (corner (beta (size F+1) l) i) := by
  obtain ⟨r,hr,e⟩ := corner_shape (beta_sum p le_rfl) i pos ord
  have q := mem_diagrams.mp hr
  have gr : g r := by
    apply cg l r _ gl
    intro j
    by_cases h : j < size F+1
    · let k : Fin (size F+1) := ⟨j,h⟩
      have b := congrFun e k.rev
      simp only [beta,dec,Fin.rev_rev] at b
      change row r k.val ≤ row l k.val
      omega
    · rw [row_zero ((length_bound q).trans (by omega))];omega
  rw [corner,ite_eq_right pos.ne',← e,beta_wedge _ ((length_bound q).trans (by omega)),scalar,
    ← schur_jacobi F q]
  exact win r q gr

theorem corner_nonneg (F : Forest h) (g : List ℕ → Prop) (cg : Downward g) (c : ℚ) (hc : 0 ≤ c)
    (win : Window F g c) (p : PartitionOf (size F+1) l) (gl : g l) (i : Fin (size F+1)) :
    0 ≤ scalar F (corner (beta (size F+1) l) i) := by
  rcases Nat.eq_zero_or_pos (beta (size F+1) l i) with eq|pos
  · simp [corner,eq,scalar,R_zero]
  by_cases hi : Function.Injective (dec (beta (size F+1) l) i)
  · exact hc.trans (corner_value F g cg c win p gl i pos (dec_strict (beta_mono p _) _ hi))
  · simp only [corner,ite_eq_right pos.ne',wedge_repeat _ hi,scalar,hall_zero,R_zero,le_refl]

theorem corner_sum (F : Forest (h+1)) (p : PartitionOf (size F+1) l) :
    schur (F+leaf h) l = ∑ i, scalar F (corner (beta (size F+1) l) i) := by
  have e : Invariant (character l) := cycle_order _
  rw [schur,add_leaf F (character l) e]
  unfold scalar
  rw [← R_sum]
  apply R_congr
  intro μ hp
  rw [character_jacobi p _ (by simp;exact hp),hall,← beta_wedge l (length_bound p),delta_corner,hall_sum]

theorem window_leaf (F : Forest (h+1)) (g : List ℕ → Prop) (cg : Downward g)
    {c : ℚ} (hc : 0 ≤ c) (win : Window F g c) : Window (F+leaf h) g c := by
  intro l p gl
  rw [size_add,size_leaf] at p
  rw [corner_sum F p]
  obtain ⟨i,pos,ord⟩ := has_corner p
  exact (corner_value F g cg c win p gl i pos ord).trans
    (single_le_sum (fun j _ => corner_nonneg F g cg c hc win p gl j) (mem_univ i))

theorem window_pad (F : Forest (h+1)) (g : List ℕ → Prop) (cg : Downward g)
    {c : ℚ} (hc : 0 ≤ c) (win : Window F g c) (r : ℕ) : Window (pad F r) g c := by
  induction r with
  | zero => simpa [pad] using win
  | succ r ih =>
    have e : pad F (r+1) = pad F r + leaf h := by rw [pad,pad,succ_nsmul,add_assoc]
    rw [e];exact window_leaf _ _ cg hc ih

/-- Same quantitative gap forever, despite universal failure of global
positivity. The order of the violating shape need not stay fixed. -/
theorem permanent_escape (r : ℕ) :
    Window (pad T25 r) (fun l => row l 2 ≤ 2) (12517/10094700) ∧
    ∀ G : Forest 6, ¬SchurPositive (pad T25 r+G) := by
  constructor
  · apply window_pad T25 _ (fun l u h p => (h 2).trans p) (by norm_num)
    intro l p g
    rw [Results.order25] at p
    exact Results.lower p g
  · intro G
    rw [pad,add_assoc]; exact Alphabet.cannot_repair25 _
end Bonsai.JT
