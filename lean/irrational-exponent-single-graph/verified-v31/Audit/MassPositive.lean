module

public import Audit.MassBand
public import Audit.CycleFinish

/-! Any positive limiting exponent for the width of a path-rich band is impossible. The endpoint belongs to the large-codegree branch. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Filter PowScale
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Rect.Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}
variable {q p U c : ℕ → ℕ} {all : Bool} {t : ℝ}

theorem Start.subseq (h : Start b J H j R) (hp : StrictMono φ) :
    Start (b.sub hp) (fun i => J (φ i)) (fun i => H (φ i)) (j ∘ φ) (R ∘ φ) :=
  ⟨hp.tendsto_atTop.eventually h.data,h.mass.subseq hp⟩

theorem Start.width (h : Start b J H j R) (hv : Ambient hn F J b m R) :
    UpperRate b (wall ∘ j) 1 := by
  apply hv.degrees.charge (j:=2)
  filter_upwards [h.data,h.mass.pos] with i hi hm
  obtain ⟨_,hp⟩ := band_of_mass _ hm
  exact wall_le hi.inside hi.degree hp

theorem Start.strictly_positive (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (hj : Rate b (wall ∘ j) r) (hr : 0<r) : False := by
  rcases lt_or_ge r (1/3) with hl|hl
  · exact h.impossible hv hj hr hl
  · exact CycleGroup.impossible hv (h.data.mono fun _ he => he.inside) (hj.lo.relax hl) h.mass

theorem Start.large (h : Start b J H j R) (hv : Ambient hn F J b m R)
    (hj : LowerRate b (wall ∘ j) r) (hr : 0<r) : False := by
  obtain ⟨φ,hφ,t,ht⟩ := (h.width hv).extract hj.pos
  exact (h.subseq hφ).strictly_positive (hv.subseq hφ) ht
    (hr.trans_le ((hj.subseq hφ).compare ht.hi))

theorem start_of_excess (hv : Ambient hn F J b m R)
    (hi : ∀ᶠ i in atTop, Inside (J i) (H i)) (ha : ∀ᶠ i in atTop, 0<a i)
    (hm : LowerRate b (fun i => excess (H i) (a i)) 4) :
    ∃ j, Start b J H j R ∧ ∀ᶠ i in atTop, a i<wall (j i) := by
  choose j hj using fun i => choose_band (H i) (a i)
  refine ⟨j,⟨?_,?_⟩,?_⟩
  · filter_upwards [hi,ha,hm.pos,hv.deg] with i he hp hh hd
    exact ⟨he,hd,((hj i).2 hh).2.1 hp⟩
  · exact hm.div (Eventually.of_forall fun i => (hj i).1) hv.size.bins (by norm_num)
  · filter_upwards [hm.pos] with i hh
    exact ((hj i).2 hh).1

end Turaudit.Subcritical
