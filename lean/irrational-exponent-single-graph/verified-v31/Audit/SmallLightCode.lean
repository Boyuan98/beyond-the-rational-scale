module

public import Audit.SmallPivotFinish

/-! Pair at a coordinate with no incoming arrow. The two-step header records one supported pair of coordinates and the opposite step. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {P : Finset (Single W)} {X Y : ℕ}

def strip (b k : Bool) (t : Twin W) := (joint b (arm id k t),arm id (!k) t)

theorem strip_vary (U : Finset (Twin W)) (b k : Bool) : Vary U id b k (strip b k) 0 :=
  ⟨fun _ _ => Nat.zero_le _,fun _ _ _ _ he => congrArg Prod.snd he,
    fun _ _ _ _ he => congrArg Prod.fst he,fun _ _ _ _ he hx => arm_eq k hx (congrArg Prod.snd he)⟩

theorem strip_size (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hf : Few L Low.Step.z F) (b k : Bool) :
    (locations U (strip b k)).card ≤ (locations L (joint b)).card*F := by
  let M : W × W → Finset (Single W) := fun t => FinCount.slice L Low.Step.z t.1
  have hh := choices_le (S:=locations L (joint b)) (T:=M) (fun t _ => hf t.1)
  apply le_trans _ hh
  apply card_le_card
  intro s hs
  obtain ⟨e,he,rfl⟩ := occurs.mp hs
  have hx := hi he
  exact mem_choices.mpr ⟨appears _ (arms (p:=id) hx _),
    FinCount.mem.mpr ⟨arms (p:=id) hx _,(arm_z (!k) hx).trans (arm_z k hx).symm⟩⟩

theorem prescribed_next (sh : Shape L D) (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hf : Few L Low.Step.z F) (ht : Given U (strip b k) (other id b k)) :
    U.card ≤ (locations L (joint b)).card*F := by
  apply le_trans _ (strip_size hi hf b k)
  apply card_le_card_of_injOn (strip b k) (fun _ he => appears _ he)
  intro e he t hh hx
  have hz := (strip_vary U b k).fixed _ he _ hh hx
  apply (strip_vary U b k).recover _ he _ hh hx
  exact sh.eq (b:=b) (arms (p:=id) (hi he) k) (arms (p:=id) (hi hh) k)
    (congrArg Prod.fst hz) (congrArg Prod.snd hz) (ht _ he _ hh hx)

theorem prescribed_wit (sh : Shape L D) (hi : U ⊆ FinCount.twins L Low.Step.z)
    (hf : Few L Low.Step.z F) (ht : Given U (strip b k) (witness id k)) :
    U.card ≤ (locations L (joint b)).card*F*D := by
  apply FinCount.upper (T:=locations U (strip b k)) (f:=strip b k) (d:=D)
    (fun _ he => appears _ he) _ |>.trans (Nat.mul_le_mul_right D (strip_size hi hf b k))
  intro s hs
  obtain ⟨e,he,rfl⟩ := occurs.mp hs
  obtain ⟨A,ha,hc⟩ := sh.choices (witness id k e) (some (!b))
  apply le_trans _ ha
  apply card_le_card_of_injOn (other id b k)
  · intro t hh
    obtain ⟨hu,hx⟩ := FinCount.mem.mp hh
    exact hc _ (arms (p:=id) (hi hu) k) (ht _ hu _ he hx)
  · intro t hu f hv hx
    obtain ⟨hu,h₁⟩ := FinCount.mem.mp hu
    obtain ⟨hv,h₂⟩ := FinCount.mem.mp hv
    have hy := h₁.trans h₂.symm
    have hz := (strip_vary U b k).fixed _ hu _ hv hy
    apply (strip_vary U b k).recover _ hu _ hv hy
    exact sh.eq (b:=b) (arms (p:=id) (hi hu) k) (arms (p:=id) (hi hv) k)
      (congrArg Prod.fst hz) (congrArg Prod.snd hz) hx

end Turaudit.Small
