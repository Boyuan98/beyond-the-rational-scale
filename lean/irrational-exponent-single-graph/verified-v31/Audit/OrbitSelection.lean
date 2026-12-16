module

public import Audit.OrbitObserve

/-! One uniform selection theorem for all actual local planes. The characteristic threshold is fixed before requesting extra consistency. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.OrbitRead
open Finset Fibre Slice OrbitRows Perturb Local
open scoped Classical
open Project PlaneModel Vectors Filter
variable {k : ℕ} [NeZero k]

def Selects (k n p q : ℕ) :=
  ∀ u l : ℕ, ∃ L : ℕ, ∀ {Y : Condition k}
    {R I J : Type} [Field R] [Fintype R] {x : I → Vec R} {j : J → Vec R}
    {V : Finset R} {A : ∀ w : Scene Y R, Gate k n w.T.K},
    High Y p → q≤Fintype.card R →
    Access (base Y x j) (K:=fun w => w.T.K) (fun w => w.φ) A V u →
    (∀ w, (A w).σ=Outer.rot w.T) → (Fintype.card R:ℝ)^(beta k)≤V.card →
    Cons (base Y x j) L → Seen Y x j l

theorem selection (hk : Admissible k) (n : ℕ) : ∃ p q, Selects k n p q := by
  let m := 2*k+1
  let b := (k-1)/117
  have hb : b*117+1=k := by
    have ht := hk.2.2
    unfold Nat.ModEq at ht
    unfold b
    omega
  have h₂ := hk.2.1.one_lt
  obtain ⟨Z,hZ⟩ := moving k n
  obtain ⟨D,hD⟩ := choose_trial (m:=m) n hk.2.1 hb (by unfold m;omega)
  obtain ⟨q,hq⟩ := eventually_atTop.mp (prerequisites hk.1 hb m D Z)
  obtain ⟨p,f,hf⟩ := formula (regular k n b m (3*k))
  refine ⟨max p D,q,?_⟩
  intro u l
  let L := f (charge b m (3*k) u) (l+Outer.budget k+2)
  refine ⟨need k b m D Z u L,?_⟩
  intro Y R I J _ _ x j V A hp hR ha hr hv hc
  have hs := hq _ hR
  have hh := fun w : Scene Y R => lt_of_le_of_lt (le_max_right p D) (hp _ _ w.ok)
  obtain ⟨Δ,F,hd,hc',hF,ht,hm⟩ := ha.prepare (by unfold m;omega) hZ hD hh
    (hs.2 _ hv) hs.1 hv hc
  have ht' := observes h₂ (ha.extend hd) hr F hF ht
  have hp' : High Y p := fun T P h => lt_of_le_of_lt (le_max_left p D) (hp T P h)
  obtain ⟨τ,hτ⟩ := hf (b:=l+Outer.budget k+2) hp' hd ht' hc'
  exact seen hd hr hm τ hτ

end Turaudit.OrbitRead
