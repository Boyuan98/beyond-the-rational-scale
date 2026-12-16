module

public import Audit.MassOneSide
public import Audit.MassBridge

/-! Pass from an ordinary bipartite graph to the two rectangular tables without discarding any counted path or including any diagonal. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}

def half (c : G.Coloring (Fin 2)) (a : Fin 2) : Reln W := fun x y => G.Adj x y ∧ c y=a

theorem inside (c : G.Coloring (Fin 2)) (a : Fin 2) : Inside G (half c a) := by
  refine ⟨fun _ _ ht => ht.1,disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨y,he⟩ := card_pos.mp ((in_rows _).mp hx)
  obtain ⟨z,hz⟩ := card_pos.mp ((in_rows _).mp hy)
  obtain ⟨h,h₀⟩ := (in_nb _).mp he
  exact c.valid h (((in_nb _).mp hz).2.trans h₀.symm)

omit [Fintype W] in
theorem separate (hb : G.IsBipartite) (w x y : W) (hx : G.Adj w x) (hy : G.Adj w y) : ¬G.Adj x y := by
  obtain ⟨c⟩ := hb
  exact fun hh => (show ∀ i j k : Fin 2, i≠j → i≠k → j≠k → False by decide)
    _ _ _ (c.valid hx) (c.valid hy) (c.valid hh)

theorem one_code (c : G.Coloring (Fin 2)) (he : x≠y) :
    (code (half c 0) (x,y)).card=cod G x y ∨ (code (half c 1) (x,y)).card=cod G x y := by
  have hh (a : Fin 2) (h : c x≠a) : (code (half c a) (x,y)).card=cod G x y := by
    rw [← Low.cn_count]
    apply congrArg Finset.card
    ext z
    rw [in_code,Low.cn_mem]
    constructor
    · intro hx
      exact ⟨hx.2.1.1,hx.2.2.1⟩
    · rintro ⟨hx,hy⟩
      have hz := (show ∀ i j k : Fin 2, i≠j → i≠k → k=j by decide) _ _ _ h (c.valid hx)
      exact ⟨he,⟨hx,hz⟩,hy,hz⟩
  by_cases h : c x=0
  · exact Or.inr (hh 1 (by rw [h];decide))
  · exact Or.inl (hh 0 h)

theorem heavy_bound (c : G.Coloring (Fin 2)) (ha : 2≤a) :
    heavy G a ≤ excess (half c 0) 1 + excess (half c 1) 1 := by
  rw [excess,excess,sum_filter,sum_filter,← sum_add_distrib,Fintype.sum_prod_type]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  split
  · next h =>
    rcases one_code c h.1 with he|he
    · rw [he,ite_eq_left (show 1 < cod G x y from ha.trans h.2)]
      exact Nat.le_add_right _ _
    · rw [he,ite_eq_left (show 1 < cod G x y from ha.trans h.2)]
      exact Nat.le_add_left _ _
  · exact Nat.zero_le _

theorem one_side (hb : G.IsBipartite) (ha : 2≤a) :
    ∃ H : Reln W, Inside G H ∧ heavy G a ≤ 2*excess H 1 := by
  obtain ⟨c⟩ := hb
  have ht := heavy_bound c ha
  rcases le_total (excess (half c 0) 1) (excess (half c 1) 1) with h|h
  · exact ⟨_,inside c 1,by omega⟩
  · exact ⟨_,inside c 0,by omega⟩

end Turaudit.Mass
