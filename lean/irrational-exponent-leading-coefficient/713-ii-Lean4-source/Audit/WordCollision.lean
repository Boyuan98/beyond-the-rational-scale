module

public import Audit.WordDraw

/-! Counting the discarded option pairs. Collisions and hits to the five indices are covered without any assumption of independence after restrictions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {N b₀ : ℝ}

def spoilt (T : Tables s G q) (x y : W) (p : Track W) :=
  univ.filter fun a : Draw T x y => ¬ Clear (draw T x y p a)

theorem hit_size (T : Tables s G q) (x : W) (p : Track W) :
    (univ.filter (Sample.hits T.coords (univ.image p) x)).card ≤ 10 := by
  have h := Sample.hits_card T.coords (coord_inj T) (univ.image p) x
  rw [Fintype.card_subtype] at h
  have hh : (univ.image p).card ≤ 5 := card_image_le.trans (by simp)
  exact h.trans (Nat.mul_le_mul_left _ hh)

theorem spoilt_count (T : Tables s G q) (x y : W) (p : Track W) :
    (spoilt T x y p).card ≤ 24*(T.indices .A).card := by
  let F := fun z => univ.filter (Sample.hits T.coords (univ.image p) z)
  let L : Finset (Draw T x y) := F x ×ˢ univ
  let R : Finset (Draw T x y) := univ ×ˢ F y
  let C := univ.filter (Sample.collision T.coords x y)
  have hc : C.card ≤ 4*(T.indices .A).card := by
    have hh := Sample.collision_card T.coords (coord_inj T) x y
    rw [Fintype.card_subtype] at hh
    exact hh.trans (Nat.mul_le_mul_left _ (options_upper T y))
  have hl : L.card ≤ 10*(T.indices .A).card := by
    rw [show L=F x ×ˢ univ from rfl,card_product,card_univ]
    exact Nat.mul_le_mul (hit_size T x p) (options_upper T y)
  have hr : R.card ≤ 10*(T.indices .A).card := by
    rw [show R=univ ×ˢ F y from rfl,card_product,card_univ,mul_comm]
    exact Nat.mul_le_mul (hit_size T y p) (options_upper T x)
  have hs : spoilt T x y p ⊆ C ∪ L ∪ R := by
    rintro ⟨a,b⟩ he
    have hn := (mem_filter.mp he).2
    by_cases hc : Sample.collision T.coords x y (a,b)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hc⟩))
    by_cases hx : Sample.hits T.coords (univ.image p) x a
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,mem_univ _⟩))
    have hh : Sample.hits T.coords (univ.image p) y b := by
      by_contra h
      exact hn (draw_clear hc hx h)
    exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  have hh := card_le_card hs
  have hu := card_union_le C L
  have hv := card_union_le (C ∪ L) R
  omega

end Turaudit.Transport
