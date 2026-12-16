module

public import Audit.MassCleaning
public import Audit.RateGap

/-! Literal logarithmic formulation of the heavy-path proposition. The strictly positive exponent gap belongs to the given ambient sequence. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Mass
open Finset SimpleGraph Rect Cubic Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {k u : ℕ → ℕ}

theorem power_saving (hv : Ambient hn F J b m R)
    (hb : ∀ᶠ i in atTop, (J i).IsBipartite)
    (ha : ∀ᶠ i in atTop, 2≤u i) :
    Saving b (fun i => heavy (J i) (u i)) 4 := by
  by_contra he
  obtain ⟨φ,hφ,hl⟩ := extract_without_saving he
  exact impossible (u:=u ∘ φ) (hv.subseq hφ) (hφ.tendsto_atTop.eventually hb)
    (hφ.tendsto_atTop.eventually ha) hl

theorem log_limsup (hv : Ambient hn F J b m R)
    (hb : ∀ᶠ i in atTop, (J i).IsBipartite)
    (ha : ∀ᶠ i in atTop, 2≤u i) :
    Filter.limsup (fun i => logb (b.N i) (1+(heavy (J i) (u i):ℝ))) atTop < 4 :=
  (power_saving hv hb ha).limsup (by norm_num)

end Turaudit.Mass
