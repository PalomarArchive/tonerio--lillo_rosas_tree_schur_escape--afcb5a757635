module

public import Record.Schur.Wedge

@[expose] public section

/-! A finite packet of shifted beta-sites. We drop repeated sites immediately:
their determinant is identically zero, not merely zero at a specialization. -/
noncomputable section
namespace Bonsai.JT
open Finset Matrix MvPolynomial
open scoped Classical
variable {N : ℕ}

def packets : List ℕ → State N → Multiset (State N)
  | [], v => {v}
  | k::μ, v => (univ : Finset (Fin N)).val.bind fun i =>
    if Function.Injective (raise v i k) then packets μ (raise v i k) else 0

theorem packets_sum {R : Type} [AddCommMonoid R] (k : ℕ) (μ : List ℕ) (v : State N)
    (f : State N → R) :
    ((packets (k::μ) v).map f).sum = ∑ i, if Function.Injective (raise v i k) then
      ((packets μ (raise v i k)).map f).sum else 0 := by
  rw [packets,Multiset.map_bind,Multiset.sum_bind]
  change ∑ i : Fin N, _ = _
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem sum_raise (v : State N) (i : Fin N) (k : ℕ) :
    ∑ j, raise v i k j = (∑ j, v j) + k := by
  simp [raise,sum_add_distrib]

theorem packet_spec {μ : List ℕ} {v w : State N} (hv : Function.Injective v)
    (hw : w ∈ packets μ v) : Function.Injective w ∧ (∑ j, w j) = (∑ j, v j) + μ.sum := by
  induction μ generalizing v with
  | nil =>
    simp [packets] at hw
    subst w; exact ⟨hv,by simp⟩
  | cons k μ ih =>
    rw [packets] at hw
    obtain ⟨i,_,h⟩ := Multiset.mem_bind.mp hw
    by_cases e : Function.Injective (raise v i k)
    · rw [ite_eq_left e] at h
      obtain ⟨hin,q⟩ := ih e h
      exact ⟨hin,by rw [q,sum_raise,List.sum_cons,add_assoc]⟩
    · rw [ite_eq_right e] at h; simp at h

theorem hall_packet (v w : State N) (μ : List ℕ) (hp : ∀ k ∈ μ, 0 < k) :
    hall μ (bracket v w) = ((packets μ w).map (fun u => eps (bracket v u))).sum := by
  induction μ generalizing w with
  | nil => simp [packets,hall]
  | cons k μ ih =>
    rw [hall,d_bracket v w (hp k (by simp)),hall_sum,packets_sum]
    apply sum_congr rfl
    intro i _
    split
    · exact ih _ (fun j hj => hp j (List.mem_cons_of_mem _ hj))
    · rename_i h; rw [bracket_repeat _ _ h,hall_zero]

theorem wedge_repeat (v : State N) (h : ¬Function.Injective v) : wedge v = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,e,ne⟩ := h
  apply det_zero_of_row_eq ne
  funext k
  simp [kernel,e]

theorem inherited {v : State N} {i : Fin N} {k m : ℕ} (hk : 0 < k)
    (occ : ∀ t < k+m, ∃ j, v j = t) (hi : Function.Injective (raise v i k)) :
    ∀ t < m, ∃ j, raise v i k j = t := by
  intro t ht
  obtain ⟨j,hj⟩ := occ t (by omega)
  have ne : j ≠ i := by
    rintro rfl
    obtain ⟨q,hq⟩ := occ (t+k) (by omega)
    have hn : q ≠ j := by rintro rfl; omega
    exact hn (hi (by simp [raise,hn,hj,hq]))
  exact ⟨j,by simp [raise,ne,hj]⟩

def powerWord (μ : List ℕ) : Sym := (μ.map power).prod

theorem power_packet (μ : List ℕ) (hp : ∀ k ∈ μ, 0 < k) (v : State N) (bd : μ.sum ≤ N)
    (occ : ∀ t < μ.sum, ∃ j, v j = t) :
    ((packets μ v).map wedge).sum = wedge v * powerWord μ := by
  induction μ generalizing v with
  | nil => simp [packets,powerWord]
  | cons k μ ih =>
    have hk := hp k (by simp)
    rw [List.sum_cons] at occ bd
    have h : powerWord (k::μ) = power k * powerWord μ := by simp [powerWord]
    rw [packets_sum,h,← mul_assoc,
      ← bump v hk (by omega) (fun t ht => occ t (by omega)),Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    split
    · rename_i hi
      exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) _ (by omega) (inherited hk occ hi)
    · rename_i hi
      rw [wedge_repeat _ hi,zero_mul]

theorem multiply_cycles (μ : List ℕ) (hp : ∀ k ∈ μ, 0 < k) (b : μ.sum ≤ N) :
    powerWord μ = ((packets μ (base N)).map wedge).sum := by
  rw [power_packet μ hp _ b (fun t ht => ⟨⟨t,by omega⟩,rfl⟩),base_wedge,one_mul]

/-- A determinant of Kronecker deltas. Its contribution on matching sites
is exactly the sign from straightening the beta sequence. -/
theorem eps_bracket (v w : State N) :
    eps (bracket v w) = (Matrix.of fun i j => if w j = v i then (1:ℚ) else 0).det := by
  rw [bracket,RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact (eps_part _ _).1

theorem matching {v w : State N} (hw : Function.Injective w) (e : univ.image v = univ.image w) :
    C (eps (bracket v w))*wedge v = wedge w := by
  have hs (i : Fin N) : ∃ j, v j = w i := by
    have hi : w i ∈ univ.image v := e.symm ▸ mem_image_of_mem w (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact ⟨j,hj⟩
  choose f hf using hs
  have inj : Function.Injective f := fun i j h => hw (by rw [← hf,← hf,h])
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have hv : Function.Injective v := by
    intro a b h
    obtain ⟨i,rfl⟩ := σ.surjective a
    obtain ⟨j,rfl⟩ := σ.surjective b
    exact congrArg σ (hw ((hf i).symm.trans (h.trans (hf j))))
  have e1 : (Matrix.of fun i j => if w j = v i then (1:ℚ) else 0) =
      (1 : Matrix (Fin N) (Fin N) ℚ).submatrix id σ := by
    apply Matrix.ext
    intro i j
    simp only [of_apply,submatrix_apply,← hf j,hv.eq_iff]
    exact if_congr (eq_comm (a := f j)) rfl rfl
  have e2 : kernel w (base N) = (kernel v (base N)).submatrix σ id := by
    apply Matrix.ext
    intro i j
    change part H (w i) j = part H (v (f i)) j
    rw [hf]
  rw [eps_bracket,e1,det_permute',Matrix.det_one,mul_one,map_intCast,wedge,wedge,
    bracket,bracket,e2,det_permute]

theorem mismatch {v w : State N} (hv : Function.Injective v) (hw : Function.Injective w)
    (e : univ.image v ≠ univ.image w) : eps (bracket v w) = 0 := by
  have hn : ¬univ.image w ⊆ univ.image v := by
    intro h
    exact e (eq_of_subset_of_card_le h (by rw [card_image_of_injective _ hv,
      card_image_of_injective _ hw])).symm
  obtain ⟨x,hx,hn⟩ := not_subset.mp hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [eps_bracket]
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro j
  exact ite_eq_right (fun h => hn (mem_image.mpr ⟨j,mem_univ _,h.symm⟩))
end Bonsai.JT
