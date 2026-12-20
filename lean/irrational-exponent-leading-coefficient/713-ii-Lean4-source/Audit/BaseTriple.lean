module

public import Audit.BaseStart

/-! For a retained record the three point coordinates are distinct and the designated witness belongs to their full common neighbourhood. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Turaudit.Small Filter PowScale
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {G : SimpleGraph W}
    {x y w A : W} {a j K n R q L p : ℕ} {hn : R0.Legal n}
variable {t u : Record W} {S : Finset (Record W)} {all : Bool} {τ : Slot → Slot}
variable {e f : Single W} {Z : ℕ}

def coords (e : Single W) : Tri W := (e.z,e.r false,e.r true)

omit [Fintype W] in
theorem from_coords (he : coords e=coords f) (hw : e.w=f.w) : e=f := by
  obtain ⟨hz,hp⟩ := Prod.mk.inj he
  obtain ⟨hx,hy⟩ := Prod.mk.inj hp
  exact Low.move_eq (a:=none) (b:=some false) (c:=some true)
    hw hz hx hy (by rintro (_|(_|_)) <;> simp)

theorem ReadyStep.points (h : ReadyStep hn G H K j all t) :
    Function.Injective (Low.point t.1) := by
  intro a b he
  exact Sum.inl.inj (h.play.inj (show Low.assign t.2 t.1 (.inl a)=
    Low.assign t.2 t.1 (.inl b) from he))

theorem ReadyStep.member (h : ReadyStep hn G H K j all t) :
    t.1.w ∈ Cubic.fibre (rev H) (coords t.1) := by
  apply (in_fibre _).mpr
  refine ⟨?_,(incident h.used none).2.1,(incident h.used (some false)).2.1,
    (incident h.used (some true)).2.1⟩
  exact ⟨h.points.ne (show (none : Slot) ≠ some false by decide),
    h.points.ne (show (none : Slot) ≠ some true by decide),
    h.points.ne (show (some false : Slot) ≠ some true by decide)⟩

def light (H : Reln W) (Z : ℕ) (t : Record W) :=
  (Cubic.fibre (rev H) (coords t.1)).card ≤ Z

def completions (H : Reln W) (u : Tri W) :=
  nb (rev H) u.1 ×ˢ nb (rev H) u.2.1 ×ˢ nb (rev H) u.2.2

theorem Data.complete (h : Data G H j R) (u : Tri W) :
    (completions H u).card ≤ R^3 := by
  rw [completions,card_product,card_product,pow_succ' _ 2,sq]
  exact Nat.mul_le_mul (h.right _) (Nat.mul_le_mul (h.right _) (h.right _))

def baseTri (t : Record W) := (t.2 none,t.2 (some false),t.2 (some true))

theorem ReadyStep.at_bases (h : ReadyStep hn G H K j all t) :
    baseTri t ∈ completions H (coords t.1) := by
  exact mem_product.mpr ⟨(in_nb _).mpr (incident h.used none).2.2,mem_product.mpr
    ⟨(in_nb _).mpr (incident h.used (some false)).2.2,
      (in_nb _).mpr (incident h.used (some true)).2.2⟩⟩

omit [Fintype W] in
theorem base_ext (he : baseTri t=baseTri u) : t.2=u.2 := by
  obtain ⟨hh,hy⟩ := Prod.mk.inj he
  obtain ⟨hx,hz⟩ := Prod.mk.inj hy
  funext i
  rcases i with _|(_|_)
  · exact hh
  · exact hx
  · exact hz

end Turaudit.Subcritical
