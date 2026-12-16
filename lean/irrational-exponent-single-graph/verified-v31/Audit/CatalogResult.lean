module

public import Audit.CatalogHost

/-! The list itself is no longer an external input. The remaining recognition premise uses labelled small tests, not occurrences of the forbidden graph or any claimed mixing estimates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
open Filter Boards
set_option exponentiation.threshold 50000
variable {k m J p₀ : ℕ} {C : Set Model} {c : ℝ} {R : Relation}

def Read (C : Set Model) (m : ℕ) (R : Relation) :=
  ∀ᶠ N : ℝ in atTop, ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (h : ℝ)
    (q K : ℕ) (s : UnitScale) (T : Tables s G q)
    (p : Routing.Plan (Routing.comp T K N) N),
    Platform C m p h → GeoMix.Located R G N h

theorem recognize (hr : Read C m R) : GeoMix.Recognition (book C m) R := by
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hx.eventually hr] with n hn
  intro h v G s q T p hs
  exact hn (Fin v) G h q _ s T p (platform hs)

def labelGraph {P L U V : Type} [Fintype P] [Fintype L] [Fintype U] [Fintype V]
    (B : Glue.Block U V) (I : P → L → Prop) := Core.numbered (Glue.final (Glue.triple B) I)

def forbidden (hk : Admissible k) (C : Set Model) (m : ℕ) :=
  let ha := Wire.legal_of_k k (by have := hk.1;omega)
  labelGraph (Glue.small ha) (Wire.incidence (claims (list C m)) (trees (list C m)))

theorem result (hl : Mass.Law.{0,0} k) (hk : Admissible k) (hm : 3≤m)
    (hJ : 0<J) (hc : 0<c) (hs : Supply (models C) k J p₀ c)
    (hr : Read C m R) (hd : Counting k R) :
    Core.Outcome (forbidden hk C m) k := by
  have h := hk.1
  let ha := Wire.legal_of_k k (by omega)
  exact Wire.after_two hl h ha (by omega) (book C m) (positive C hm) hJ hc
    (model_supply m hs) hd (GeoMix.plane h (recognize hr))

theorem choose (K : ℕ) :
    ∃ k, K<k ∧ ∃ hk : Admissible k,
      ∀ (C : Set Model) (m J p₀ : ℕ) (c : ℝ) (R : Relation), 3≤m → 0<J → 0<c →
        Supply (models C) k J p₀ c → Read C m R → Counting k R →
        Core.Outcome (forbidden hk C m) k := by
  obtain ⟨k,hk,ha,hl⟩ := Mass.choose.{0,0} K
  exact ⟨k,hk,ha,fun _ _ _ _ _ _ => result hl ha⟩

end Turaudit.Catalog
