module

public import Audit.SmallRekey

/-! Choose which endpoint is shared after the intersections have been formed. In the sparse case the selected anchor uses the original two unscreened fibres. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {V : Finset (Twin W)} {e f : Twin W}
variable {C : Finset ((W × W) × W)} {P : Finset (W × W)} {Y : ℕ}
variable {Z : ℕ}

def supported (L : Finset (Single W)) (K : ℕ) (e : Single W) :=
  ∀ b, K ≤ (FinCount.slice L (joint b) (joint b e)).card

def anchors (U : Finset (Twin W)) (b : Bool) := locations U (anchor b)
def poles (U : Finset (Twin W)) := locations U pole

theorem match_false (b : Bool) : Matches (W:=W) (switch b) (joint b) (joint false) := by
  intro e f
  change (e.r b,e.z)=(f.r b,f.z) ↔ (e.z,e.r b)=(f.z,f.r b)
  rw [Prod.mk.injEq,Prod.mk.injEq,and_comm]

theorem match_true (b : Bool) : Matches (W:=W) (switch b) across (joint true) := by
  intro e f
  change (e.r b,e.r (!b))=(f.r b,f.r (!b)) ↔ across e=across f
  cases b
  · rfl
  · simp only [Bool.not_true,across,Prod.mk.injEq];exact and_comm

theorem match_pair (b : Bool) : Matches (W:=W) (switch b) (joint (!b)) across := by
  intro e f
  rfl

theorem match_row (b : Bool) : Matches (W:=W) (switch b) (row (!b)) (row true) := by
  intro e f
  rfl

theorem Links.active (h : Links L U)
    (ht : ∀ e ∈ U, supported L K e.1 ∧ supported L K e.2) (b : Bool) :
    Active (permute (switch b) L) (anchors U b) K := by
  have he (e : Single W) (hh : supported L K e) :
      K ≤ (fibre (permute (switch b) L) (e.r b) e.z).card :=
    (hh b).trans_eq ((match_false b).fibre (switch_inj b) L e).symm
  constructor
  · intro t hx
    obtain ⟨e,hu,rfl⟩ := occurs.mp hx
    exact h.apart _ hu
  · intro t hx
    obtain ⟨e,hu,rfl⟩ := occurs.mp hx
    exact he _ (ht _ hu).1
  · intro t hx
    obtain ⟨e,hu,rfl⟩ := occurs.mp hx
    change K ≤ (fibre _ (e.1.r b) e.2.z).card
    rw [h.same _ hu]
    exact he _ (ht _ hu).2

theorem Links.thin [Fintype W] (h : Links L U) (sh : Shape L D)
    (ht : ∀ e ∈ U, supported L K e.1 ∧ supported L K e.2)
    (hp : ∀ b, (locations L (row b)).card ≤ R)
    (hf : ∀ b, Few L (joint b) B) (ha : Few L across Y)
    (hk : 0<K) (hg : Cap W m g) (hs : Closed L m) (hd : 2*(g+3)*D ≤ K)
    (hm : (poles U).card*Z ≤ 2*(anchors U b).card) (h₀ : 8*(g+3)*B^2 ≤ Z*K^2) :
    (anchors U b).card*K^2 ≤ 4*(g+3)*(R^2*((Y+D^2+B)*Y)) := by
  have hi := switch_inj b
  apply Small.thin (h.active ht b) (sh.permute hi) _ _ ((match_false b).few hi (hf b))
    ((match_true b).few hi ha) ((match_pair b).few hi (hf _)) hk hg (hs _ hi) hd hm h₀
  · intro t he
    obtain ⟨e,hu,rfl⟩ := occurs.mp he
    exact appears pole hu
  · rw [(match_row b).size]
    exact hp _

end Turaudit.Small
