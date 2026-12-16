module

public import Audit.WalkUnion

/-! Close the weight argument with an integer power criterion. We keep
the finite label alphabets separate throughout. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Walk
open Finset Matrix Reflect
open scoped Classical
variable {V E L M : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype L] [Fintype M]

structure Labels (V E L M : Type*) where
  src : E → V
  dst : E → V
  edge : E → Finset L
  tags : V → Finset M
  adjacent : ∀ e, Disjoint (tags (src e)) (tags (dst e))

abbrev A (W : E → Mat V) := ∑ e, W e
def B (D : Labels V E L M) (W : E → Mat V) (i : L) := trans W fun e => i ∈ D.edge e
def P (D : Labels V E L M) (i : M) : Mat V :=
  diagonal fun x => if i ∈ D.tags x then 1 else 0

def Rain (D : Labels V E L M) (l : ℕ) :=
  ∃ d : Fin l → E, follows D.src D.dst d ∧ Good D.edge d ∧ Good (D.tags ∘ D.src) d

structure Certified (D : Labels V E L M) (W : E → Mat V) (u : V → ℝ) (s ρ : ℝ) : Prop where
  weight : ∀ e, Nonneg (W e)
  support : ∀ e x y, W e x y ≠ 0 → D.src e=x ∧ D.dst e=y
  upos : ∀ x, 0 < u x
  eigen : A W *ᵥ u = u
  symm : (A W)ᵀ=A W
  bs : ∀ i, (B D W i)ᵀ=B D W i
  eb : ∀ x, ∑ i, (B D W i *ᵥ u) x ≤ s*u x
  es : ∀ i x, (B D W i *ᵥ u) x ≤ ρ*u x
  vb : ∀ x, ∑ i, (P D i *ᵥ u) x ≤ s*u x
  vs : ∀ i x, (A W *ᵥ P D i *ᵥ u) x ≤ ρ*u x

variable {D : Labels V E L M} {W : E → Mat V} {u : V → ℝ} {s ρ : ℝ}

omit [Fintype V] [Fintype L] [Fintype M] [DecidableEq V] in
theorem part_nn (h : ∀ e, Nonneg (W e)) (q : E → Prop) : Nonneg (trans W q) := by
  intro x y
  unfold trans
  rw [Matrix.sum_apply]
  exact sum_nonneg fun e _ => h e x y

theorem adj_nn (h : Certified D W u s ρ) : Nonneg (A W) := by
  intro x y
  unfold A
  rw [Matrix.sum_apply]
  exact sum_nonneg fun e _ => h.weight e x y

theorem tag_part (h : Certified D W u s ρ) (i : M) :
    trans W (fun e => i ∈ D.tags (D.src e)) = P D i * A W := by
  ext x y
  unfold P trans A
  rw [diagonal_mul,Matrix.sum_apply,Matrix.sum_apply,Finset.sum_filter,Finset.mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases hw : W e x y=0
  · simp [hw]
  · have he := (h.support e x y hw).1
    by_cases hi : i ∈ D.tags x <;> simp [he,hi]

theorem edge_bill (h : Certified D W u s ρ) (hs : 0 ≤ s) (hr : 0 ≤ ρ)
    (n : ℕ) (i j : Fin (2*(n+1))) :
    bill W D.edge i j ≤ s*ρ*moments (A W) n := by
  have hp := mul_nonneg (mul_nonneg hs hr) (t_nonneg h.symm n)
  by_cases hij : i<j
  · have ht : i.val < j.val := hij
    let g := j.val-i.val-1
    let k := 2*(n+1)-j.val-1
    apply (bill_le h.weight D.edge i j).trans
    apply le_trans _ (edge_collision (B D W) h.symm h.upos
      (fun a => part_nn h.weight _) h.bs hr h.eb h.es n g (k+i.val) (by omega))
    exact le_of_eq (sum_congr rfl fun a _ =>
      trace_marked W i j (fun e => a ∈ D.edge e) (g:=g) (k:=k) (by omega) (by omega))
  · rw [no_bill _ hij]
    exact hp

theorem neighbour_bill (h : Certified D W u s ρ) {n : ℕ} (i j : Fin n)
    (hi : i.val+1=j.val ∨ i.val+1=n ∧ j.val=0) :
    bill W (D.tags ∘ D.src) i j = 0 := by
  apply sum_eq_zero
  intro d _
  unfold loss
  split
  · next h' =>
    by_contra hn
    have hf := as_closed h.support hn i j hi
    apply h'.2
    change Disjoint (D.tags (D.src (d i))) (D.tags (D.src (d j)))
    rw [← hf]
    exact D.adjacent _
  · rfl

theorem state_bill (h : Certified D W u s ρ) (hs : 0 ≤ s) (hr : 0 ≤ ρ)
    (n : ℕ) (i j : Fin (2*(n+1))) :
    bill W (D.tags ∘ D.src) i j ≤ s*ρ*moments (A W) n := by
  have hp := mul_nonneg (mul_nonneg hs hr) (t_nonneg h.symm n)
  by_cases hij : i<j
  · have ht : i.val < j.val := hij
    by_cases hx : i.val+1=j.val
    · exact (neighbour_bill h i j (Or.inl hx)).trans_le hp
    by_cases hy : j.val+1=2*(n+1) ∧ i.val=0
    · apply le_trans _ hp
      apply le_of_eq
      apply sum_eq_zero
      intro d _
      unfold loss
      split
      · next h' =>
        by_contra hn
        have hf := as_closed h.support hn j i (Or.inr hy)
        apply h'.2
        change Disjoint (D.tags (D.src (d i))) (D.tags (D.src (d j)))
        rw [← hf]
        exact (D.adjacent _).symm
      · rfl
    let g := j.val-i.val-1
    let k := 2*(n+1)-j.val-1
    have hnn : ∀ i, Nonneg (P D i) := by
      intro a x y
      rw [P,diagonal_apply]
      split_ifs <;> norm_num
    have hsym : ∀ i, (P D i)ᵀ=P D i := fun _ => diagonal_transpose _
    apply (bill_le h.weight _ i j).trans
    apply le_trans _ (state_collision (P D) h.symm h.upos h.eigen (adj_nn h)
      hnn hsym hr h.vb h.vs n (g+1) (k+i.val+1) (by omega) (by omega) (by omega))
    exact le_of_eq (sum_congr rfl fun a _ =>
      state_mark i j W _ (P D a) (tag_part h a) (g:=g) (k:=k) (by omega) (by omega))
  · rw [no_bill _ hij]
    exact hp

theorem certified_walk [Nonempty V] (h : Certified D W u s ρ) (hs : 0 ≤ s) (hr : 0 ≤ ρ)
    (n : ℕ) (small : (2*((2*(n+1):ℕ):ℝ)^2*(s*ρ))^(n+1)*(Fintype.card V:ℝ)<1) :
    Rain D (2*(n+1)) := by
  apply Walk.union h.weight h.support D.edge (D.tags ∘ D.src) (edge_bill h hs hr n)
    (state_bill h hs hr n)
  rw [← _root_.mul_assoc]
  exact criterion h.symm h.upos h.eigen (by positivity) n small

end Turaudit.Walk
