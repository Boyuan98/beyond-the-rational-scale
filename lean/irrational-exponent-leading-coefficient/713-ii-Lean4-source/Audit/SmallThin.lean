module

public import Audit.SmallLabels
public import Audit.SmallGatherVary

/-! In thin intersections charge the shared coordinate to the number of used poles. All other costs use conditional variation or the opposite-state bound. -/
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

theorem Active.tests (h : Active L C K) (sh : Shape L D)
    (hc : ∀ t ∈ C, t.1 ∈ P) (hp : (locations L (row true)).card ≤ R)
    (ht : Few L (joint false) B) (hf : Few L (joint true) Y)
    (ha : Few L across B) (hk : 0<K) :
    Costs (gather L C) id
      (P.card*(B*B)+R^2*((Y+D^2+B)*Y)+(gather L C).card*D/K) := by
  have hi : gather L C ⊆ FinCount.twins L Low.Step.z := filter_subset _ _
  have hx := central (b:=false) hi (fun _ he => hc _ (gather_mem.mp he).2.2) ht
  have hh := side_cost sh hi hp hf ha
  have hu (k : Bool) := (h.vary k).limits sh gather_pairs hk
  have hv := (h.vary false).collisions sh gather_pairs hk
  refine ⟨⟨?_,?_,?_⟩,?_,hv.1.trans (Nat.le_add_left _ _)⟩
  · rintro (_|_)
    · exact hx.relax (by omega)
    · exact hh.1.relax (by omega)
  · rintro (_|_) k
    · exact (hu k).1.relax (Nat.le_add_left _ _)
    · exact (hh.2.1 k).relax (by omega)
  · rintro (_|_) k
    · exact (hu k).2.relax (Nat.le_add_left _ _)
    · exact (hh.2.2 k).relax (by omega)
  · rintro (_|_)
    · exact h.separate.trans_le (Nat.zero_le _)
    · exact hv.2.trans (Nat.le_add_left _ _)

theorem absorb_poles {A P M : ℕ} (h : A*K^2 ≤ 2*g*(P*(B*B)+M))
    (hp : P*Z ≤ 2*A) (hk : 8*g*B^2 ≤ Z*K^2) :
    A*K^2 ≤ 4*g*M := by
  have he : 4*g*(P*(B*B)) ≤ A*K^2 := by
    have h₁ := Nat.mul_le_mul_left P hk
    have h₂ := Nat.mul_le_mul_right (K^2) hp
    linarith only [h₁,h₂]
  linarith only [he,h]

theorem thin [Fintype W] (h : Active L C K) (sh : Shape L D)
    (hc : ∀ t ∈ C, t.1 ∈ P) (hp : (locations L (row true)).card ≤ R)
    (ht : Few L (joint false) B) (hf : Few L (joint true) Y)
    (ha : Few L across B) (hk : 0<K) (hg : Cap W m g) (hs : Shut L m)
    (hd : 2*(g+3)*D ≤ K)
    (hm : P.card*Z ≤ 2*C.card) (h₀ : 8*(g+3)*B^2 ≤ Z*K^2) :
    C.card*K^2 ≤ 4*(g+3)*(R^2*((Y+D^2+B)*Y)) := by
  have hh := hg.total hs gather_pairs (h.tests sh hc hp ht hf ha hk)
  exact absorb_poles (h.lower.trans (absorb hh hk hd)) hm h₀

end Turaudit.Small
