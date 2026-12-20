module

public import Audit.GeoScale

/-! Identify the remaining geometric input precisely. No size, rich-line, or common-degree conclusion is required from it once the finite coordinate field and the marked projective representation have been found. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.GeoMix
open SimpleGraph Finset PG Module
open scoped Classical
open Filter LeafSupply Routing ForestFill Boards Selector
set_option exponentiation.threshold 50000
variable {A X E P L : Type} [Fintype A] [Fintype X] [Fintype E] [Fintype P] [Fintype L]
    {d k : ℕ} {D : Specs d A X} {t : Wire.Forest X E P L} {R : Relation}
    {B : Wire.Family D t}

def Located {W : Type} (R : Relation) (G : SimpleGraph W) (N h : ℝ) :=
  ∃ Y M, Density G N h Y M ∧
    ∃ (K V : Type) (_ : Field K) (_ : Fintype K) (_ : AddCommGroup V)
      (_ : Module K V) (_ : FiniteDimensional K V) (r : Reps K V ↥Y ↥M),
      finrank K V=3 ∧ Realizes G Y M r ∧ Marked R Y M r ∧
      rightMin N ≤ (Fintype.card K:ℝ) ∧ (Fintype.card K:ℝ) ≤ qMax N

def Recognition (B : Wire.Family D t) (R : Relation) :=
  ∀ᶠ n : ℕ in atTop, ∀ (h : ℝ) (v : ℕ) (G : SimpleGraph (Fin v))
    (s : UnitScale) (q : ℕ) (T : Tables s G q)
    (p : Plan (Routing.comp T (Plant.allowance d A X E P L) (Real.sqrt n)) (Real.sqrt n)),
    Session B p h → Located R G (Real.sqrt n) h

theorem plane (hk : 10^40 < k) (hz : Recognition B R) :
    Plane (Core.numbered (Wire.H D t)) k 2 R := by
  filter_upwards [ForestFill.host hk B,hz] with n hn he
  intro h hh v G hg
  obtain ⟨s,q,T,p,_,_,_,hu⟩ := hn h hh v G hg
  obtain ⟨Y,M,hm,K,V,_,_,_,_,_,r,hd,hr,hx,hl,hk'⟩ := he h v G s q T p hu
  exact (scale hu.ambient hm hr hd hx hl hk').recovered

end Turaudit.GeoMix
