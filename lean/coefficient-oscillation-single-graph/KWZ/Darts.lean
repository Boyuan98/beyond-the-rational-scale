import KWZ.Diffuse

/-! # Reading a clean walk in the original network -/
namespace KWZ.Walk
open Matrix Finset
open scoped Classical
noncomputable section

variable {V L E : Type*} [Fintype V] [Fintype E] [Fintype L]
  {w : Net V E} {v : V → Finset L} {l : E → Finset L} {s δ : ℝ}
  {m r : ℕ}

abbrev Dart (V E : Type*) := V × V × E

def atom (g : V → ℝ) (w : Net V E) (d : Dart V E) : Matrix V V ℝ :=
  Matrix.of (fun x y => if d.1 = x then
    (if d.2.1 = y then w x y d.2.2 / (g x * g y) else 0) else 0)

def tag (v : V → Finset L) (l : E → Finset L) (d : Dart V E) (a : L) : Prop :=
  a ∈ v d.1 ∨ a ∈ l d.2.2

lemma atom_sum (g : V → ℝ) (w : Net V E) :
    ∑ d, atom g w d = matrix g w := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp [atom,matrix,Fintype.sum_prod_type,sum_divide]

omit [Fintype L] in
lemma atom_tag (g : V → ℝ) (w : Net V E) (v : V → Finset L) (l : E → Finset L) (a : L) :
    ∑ d, (if tag v l d a then atom g w d else 0) =
      matrix g (restricted w (fun x _ e => a ∈ v x ∨ a ∈ l e)) := by
  rw [← atom_sum]
  apply sum_congr rfl
  rintro ⟨x,y,e⟩ _
  ext i j
  by_cases hi : x = i
  · by_cases hj : y = j
    · subst i j
      by_cases ha : a ∈ v x ∨ a ∈ l e <;> simp [tag,atom,restricted,ha]
    · split <;> simp [atom,hj]
  · split <;> simp [atom,hi]

omit [Fintype L] in
lemma Admissible.atom_tag_sum (hg : Admissible w v l s) (g : V → ℝ) (a : L) :
    ∑ d, (if tag v l d a then atom g w d else 0) =
      combined (matrix g w) (select v) (marked g w l) a := by
  rw [atom_tag]
  ext i j
  rw [combined,add_apply,select, diagonal_mul]
  by_cases ha : a ∈ v i
  · have hz (e : E) : restricted w (fun _ _ e => a ∈ l e) i j e = 0 := by
      unfold restricted
      split
      · rename_i he
        by_contra he'
        exact disjoint_left.mp (hg.localE i j e he') ha he
      · rfl
    simp only [matrix,of_apply,marked,hz,sum_const_zero,zero_div,add_zero]
    simp [restricted,ha]
  · simp only [matrix,of_apply,marked,if_neg ha,zero_mul,zero_add]
    congr 1
    apply sum_congr rfl
    intro e _
    by_cases he : a ∈ l e <;> simp [restricted,ha,he]

def Cycle (w : Net V E) (v : V → Finset L) (l : E → Finset L) (m : ℕ) : Prop :=
  ∃ f : Fin m → Dart V E, Separated (tag v l) f ∧
    (∀ i j, i.val + 1 = j.val ∨ (i.val+1=m ∧ j.val=0) → (f i).2.1 = (f j).1) ∧
    ∀ i, w (f i).1 (f i).2.1 (f i).2.2 ≠ 0

theorem balanced_cycle [Nonempty V] (hg : Balanced w v l s δ) (he : m = 2*r+2)
    {b : ℝ} (hp : 0 < b) (hd : Fintype.card V ≤ b^m)
    (ht : (m:ℝ)^2 * (4*s*δ*b^2) < 1) : Cycle w v l m := by
  have ha : ∀ e x y, 0 ≤ atom (scale w) w e x y := by
    intro e x y
    simp only [atom,of_apply]
    split
    · split
      · exact div_nonneg (hg.nn _ _ _) (mul_nonneg (hg.scale_pos _).le (hg.scale_pos _).le)
      · exact le_rfl
    · exact le_rfl
  have hs : ∀ e x y, atom (scale w) w e x y ≠ 0 → e.1 = x ∧ e.2.1 = y := by
    intro e x y
    by_cases hx : e.1 = x
    · by_cases hy : e.2.1 = y
      · exact fun _ => ⟨hx,hy⟩
      · simp [atom,hy]
    · simp [atom,hx]
  obtain ⟨f,hf,⟨x,_,h₀,hl,hi⟩,hw⟩ := clean_cycle (src := Prod.fst)
    (dst := fun d => d.2.1) hg.local_marks ha hs (atom_sum _ _) (hg.atom_tag_sum _) he hp hd ht
  refine ⟨f,hf,?_,?_⟩
  · rintro i j (h | ⟨h,h'⟩)
    · exact hi i j h
    · exact (hl i h).trans (h₀ j h').symm
  · intro i hi
    exact hw i (by simp [atom,hi])

end
end KWZ.Walk
