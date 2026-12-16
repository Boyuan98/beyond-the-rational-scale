module

public import Audit.WordCollision

/-! Pass from a global count for the auxiliary graph to a failure estimate at a fixed ordered pair. Distinct private draws determine distinct edges. -/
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

def edgePair (e : Arrow W) := (e.path 0,e.path 4)

def rejected (T : Tables s G q) (i : Bool) (w : Spell W) (K : ℕ) (x y : W) :=
  FinCount.slice (failures T i w K) edgePair (x,y)

def rejectedDraw (T : Tables s G q) (i : Bool) (w : Spell W) (K : ℕ) (x y : W) (p : Track W) :=
  univ.filter fun o : Draw T x y => Blocked T i w K (draw T x y p o)

theorem reject_count (hr : Reads T i w p) (hx : p 0=x) (hy : p 4=y) (K : ℕ) :
    (rejectedDraw T i w K x y p).card ≤ (rejected T i w K x y).card +
      24*(T.indices .A).card := by
  let R := rejectedDraw T i w K x y p
  let B := spoilt T x y p
  have hd : (R \ B).card ≤ (rejected T i w K x y).card := by
    apply card_le_card_of_injOn _ _ (draw_inj T x y p).injOn
    intro o ho
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ho
    have hc : Clear (draw T x y p o) := by
      by_contra hn
      exact hb (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact FinCount.mem.mpr ⟨failure_mem.mpr
      ⟨draw_fits hr hx hy o,hc,(mem_filter.mp ha).2⟩,Prod.ext hx hy⟩
  have hh := le_card_sdiff B R
  have he : B.card ≤ 24*(T.indices .A).card := spoilt_count T x y p
  change R.card ≤ _
  omega

theorem reject_small (hr : Reads T i w p) (hx : p 0=x) (hy : p 4=y)
    (h : m*((rejected T i w K x y).card + 24*(T.indices .A).card) ≤
      Fintype.card (Draw T x y)) :
    Sample.small m (fun o : Draw T x y => Blocked T i w K (draw T x y p o)) := by
  unfold Sample.small
  rw [Fintype.card_subtype]
  exact (Nat.mul_le_mul_left _ (reject_count hr hx hy K)).trans h

end Turaudit.Transport
