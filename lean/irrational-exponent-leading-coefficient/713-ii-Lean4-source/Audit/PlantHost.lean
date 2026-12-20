module

public import Audit.PlantGraph

/-! An ordinary clean host avoiding the specified graph simultaneously blocks all listed tests, whenever the actual forest has been planted with injective variables. This lemma does not assume any of the tests occurs, or that other trees can be supplied. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Plant
open Selector Finset Transport Boards Routing Wire SimpleGraph
open scoped Classical
open Filter Real
set_option exponentiation.threshold 50000
variable {A X J P L : Type*} [Fintype A] [Fintype X] [Fintype J] [Fintype P] [Fintype L]
    {d k K : ℕ}

theorem eventually_big (X : Type*) [Fintype X] :
    ∀ᶠ n : ℕ in atTop, (Fintype.card X:ℝ) < finalSize (Real.sqrt n) := by
  have hx := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact hx.eventually ((tendsto_rpow_atTop (by norm_num [epsilon] :
    0<1-5000*epsilon)).eventually (eventually_gt_atTop (Fintype.card X:ℝ)))

theorem host (hk : 10^40 < k) (D : Specs d A X) (t : Wire.Forest X J P L)
    (hrt : Rooted t) (hK : 2*Fintype.card (Vertices d A X J P L) ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →
      ∀ (v : ℕ) (G : SimpleGraph (Fin v)), CleanHost (Core.numbered (H D t)) k 2 n h G →
      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q)
        (p : Plan (Routing.comp T K (Real.sqrt n)) (Real.sqrt n)),
        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧
        Prepared D t T K (Real.sqrt n) (delta k) ∧ Block D t p := by
  filter_upwards [Routing.host hk D t K,eventually_big X] with n hn he
  intro h hh v G hg
  obtain ⟨ho,s,q,T,hw,hd,hp,⟨p⟩⟩ := hn h hh v G _ (H D t) (Wire.connected D t hrt) hg
  refine ⟨s,q,T,p,hw,hd,hp,?_⟩
  intro i x hx a c y r ht hu
  exact ho (Plant.copy hp hK he ht hx hu)

theorem allowance_ok (d : ℕ) (A X J P L : Type*) [Fintype A] [Fintype X] [Fintype J]
    [Fintype P] [Fintype L] :
    2*Fintype.card (Vertices d A X J P L) ≤ allowance d A X J P L := by
  unfold allowance
  omega

end Turaudit.Plant
