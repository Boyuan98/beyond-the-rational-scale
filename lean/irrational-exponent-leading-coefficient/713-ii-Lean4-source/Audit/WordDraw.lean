module

public import Audit.WordConnect

/-! Generate a fixed-word auxiliary edge by two independent choices from the actual first-table options. These choices are recoverable from the edge. -/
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

abbrev Draw (T : Tables s G q) (x y : W) := T.options x × T.options y

def draw (T : Tables s G q) (x y : W) (p : Track W) (a : Draw T x y) : Arrow W where
  path := p
  state := fun b d => if d then T.coords y a.2 b else T.coords x a.1 b

theorem draw_inj (T : Tables s G q) (x y : W) (p : Track W) :
    Function.Injective (draw T x y p) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg (fun e : Arrow W => e.state false false) h))
    (Subtype.ext (congrArg (fun e : Arrow W => e.state false true) h))

theorem draw_fits (hr : Reads T i w p) (hx : p 0=x) (hy : p 4=y) (a : Draw T x y) :
    Fits T i w (draw T x y p a) := by
  subst x y
  refine ⟨hr,?_,?_⟩
  · rintro (_|_)
    · exact Latin.mem.mp a.1.property
    · exact Latin.mem.mp a.2.property
  rintro (_|_) <;> rfl

theorem coord_inj (T : Tables s G q) (x : W) (b : Bool) :
    Function.Injective (fun a => T.coords x a b) := by
  intro a c he
  cases b
  · exact Subtype.ext he
  · exact Subtype.ext ((T.book false).row (Latin.mem.mp a.property)
      (Latin.mem.mp c.property) he)

theorem draw_clear {o : Draw T x y} (hc : ¬Sample.collision T.coords x y o)
    (hx : ¬Sample.hits T.coords (univ.image p) x o.1)
    (hy : ¬Sample.hits T.coords (univ.image p) y o.2) :
    Clear (draw T x y p o) := by
  constructor
  · intro b
    rintro (_|_) (_|_) he
    · rfl
    · exact False.elim (hc ⟨b,b,he⟩)
    · exact False.elim (hc ⟨b,b,he.symm⟩)
    · rfl
  rw [Finset.disjoint_left]
  intro z hz he
  obtain ⟨b,(_|_),rfl⟩ := ends_mem.mp hz
  · exact hx ⟨b,he⟩
  · exact hy ⟨b,he⟩

theorem options_upper (T : Tables s G q) (x : W) :
    Fintype.card (T.options x) ≤ (T.indices .A).card := by
  simp only [Tables.options,Fintype.card_coe]
  apply card_le_card
  exact fun _ ha => (Tables.roles (Latin.mem.mp ha)).1

theorem options_lower {N b : ℝ} (h : Bounds N b T) (hx : x∈T.V) :
    N^(1-epsilon) ≤ (Fintype.card (T.options x):ℝ) := by
  simp only [Tables.options,Fintype.card_coe]
  exact h.degree false _ hx

end Turaudit.Transport
