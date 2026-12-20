module

public import Audit.HighBase

/-! The comparison uses a reference family before any coincidences are deleted. The lower bound is per nonempty original pole, while surviving fibres need only upper bounds. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect
open scoped Classical
variable {W : Type*} {D : Board W W} {G : SimpleGraph W} {n K H P d w : ℕ}
    {T U Y : Finset (Edge W W)} {q : Colour.Tuple W W} {hn : R0.Legal n} {b : Bool}

def panel (T : Finset (Edge W W)) (q : Colour.Tuple W W) := FinCount.slice T pole q
def support (T : Finset (Edge W W)) (q : Colour.Tuple W W) := (panel T q).image revTrip

structure Survey (D : Board W W) (T Y : Finset (Edge W W)) (P d w : ℕ) : Prop where
  sub : T ⊆ Y
  half : Y.card ≤ 2*T.card
  people : ∀ q, Rich.Groups (support T q) P d
  weight : ∀ q u, (FinCount.slice (panel T q) revTrip u).card ≤ w^2
  baseline : ∀ q ∈ T.image pole, (P*d*w)^2 ≤ 64*D.d*(panel Y q).card

theorem panel_sub (h : U ⊆ T) (q : Colour.Tuple W W) : panel U q ⊆ panel T q :=
  fun _ hu => FinCount.mem.mpr ⟨h (FinCount.mem.mp hu).1,(FinCount.mem.mp hu).2⟩

theorem read_support {u : Tri W} (hu : u ∈ support T q) :
    ∃ e ∈ T, pole e=q ∧ revTrip e=u := by
  obtain ⟨e,he,hh⟩ := mem_image.mp hu
  exact ⟨e,(FinCount.mem.mp he).1,(FinCount.mem.mp he).2,hh⟩

theorem by_type (hh : ∀ e ∈ T, classOf hn G K b e) (q : Colour.Tuple W W) :
    ∀ u ∈ support T q, Rich.kind hn G K q.z b u := by
  intro u hu
  obtain ⟨e,he,rfl,rfl⟩ := read_support hu
  exact hh _ he

theorem panel_mass (h : Survey D T Y P d w) (hu : U ⊆ T) (q : Colour.Tuple W W) :
    (panel U q).card ≤ (support U q).card * w^2 := by
  apply FinCount.upper (f:=revTrip) (fun _ he => mem_image_of_mem _ he)
  intro u _
  apply le_trans _ (h.weight q u)
  apply card_le_card
  exact fun _ he => FinCount.mem.mpr ⟨panel_sub hu q (FinCount.mem.mp he).1,(FinCount.mem.mp he).2⟩

variable [Fintype W]

theorem rich_rows (hl : ∀ e ∈ T, Legal D e) (hg : Inside G (tableOf D))
    (hh : ∀ e ∈ T, busy D H e) (q : Colour.Tuple W W) :
    Rich.Supply G (fun p => short D p.1 p.2) (support T q) H D.p := by
  constructor
  · exact fun _ _ _ => short_le _ _ _
  · intro u hu b i hi
    have hx := on_short D hi
    exact ⟨(hg.adj i _ hx.1).symm,(hg.adj i _ hx.2.1).symm⟩
  · intro u hu
    obtain ⟨e,he,rfl,rfl⟩ := read_support hu
    apply (busy_gt (hh _ he)).le.trans
    apply card_le_card
    intro i hi
    obtain ⟨_,hx,hy,hc⟩ := mem_filter.mp hi
    have h (b : Bool) (hp : e.wit b ∈ D.N i) : i ∈ short D (e.wit b) e.c := by
      rw [short,ite_eq_left (on_short D ((hl _ he).common b)).2.2]
      exact mem_filter.mpr ⟨mem_univ _,hp,hc⟩
    exact mem_inter.mpr ⟨h false hx,h true hy⟩

end Turaudit.High
