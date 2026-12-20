module

public import Audit.SmallOrder

/-! Selecting representatives does not require a total witness function on unused coordinates. A permutation preserves every corresponding support and fibre count. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {τ σ : Slot → Slot} {t u : Single W} {a : Slot} {P : Finset (Single W)}
variable {X Y : Type*} {p q' : Single W → X} {r : Single W → Y}

theorem representatives (S : Finset E) (x : E → X) :
    ∃ T ⊆ S, T.card=(locations S x).card ∧ Set.InjOn x T := by
  choose f hf hg using fun u : ↥(locations S x) => occurs.mp u.property
  have hi : Function.Injective f := fun u v he =>
    Subtype.ext ((hg u).symm.trans ((congrArg x he).trans (hg v)))
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro e he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    exact hf u
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  · intro e he t ht hh
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    exact congrArg f (Subtype.ext ((hg u).symm.trans (hh.trans (hg v))))

theorem loc_le {f : E → X} {g : E → Y} (S : Finset E)
    (h : ∀ u v, f u=f v → g u=g v) : (locations S g).card ≤ (locations S f).card := by
  obtain ⟨U,hu,hc,hi⟩ := representatives S g
  rw [← hc]
  exact card_le_card_of_injOn f (fun _ he => appears _ (hu he))
    (fun _ he _ ht hx => hi he ht (h _ _ hx))

def Matches (τ : Slot → Slot) (p : Single W → X) (r : Single W → Y) : Prop :=
  ∀ e t, r (reorder τ e)=r (reorder τ t) ↔ p e=p t

theorem Matches.size (h : Matches τ p r) (L : Finset (Single W)) :
    (locations (permute τ L) r).card=(locations L p).card := by
  unfold locations permute
  rw [image_image]
  change (locations L (r ∘ reorder τ)).card = (locations L p).card
  exact Nat.le_antisymm (loc_le L fun a b => (h a b).mpr) (loc_le L fun a b => (h a b).mp)

theorem Matches.fibre (h : Matches τ p r) (ht : Function.Injective τ)
    (L : Finset (Single W)) (e : Single W) :
    (FinCount.slice (permute τ L) r (r (reorder τ e))).card =
      (FinCount.slice L p (p e)).card := by
  have he : FinCount.slice (permute τ L) r (r (reorder τ e)) =
      (FinCount.slice L p (p e)).image (reorder τ) := by
    ext t
    constructor
    · intro hu
      obtain ⟨hu,hx⟩ := FinCount.mem.mp hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨v,FinCount.mem.mpr ⟨hv,(h _ _).mp hx⟩,rfl⟩
    · intro hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨hl,hx⟩ := FinCount.mem.mp hv
      exact FinCount.mem.mpr ⟨mem_image_of_mem _ hl,(h _ _).mpr hx⟩
  rw [he,card_image_of_injective _ (reorder_inj ht)]

theorem Matches.few (h : Matches τ p r) (ht : Function.Injective τ) (he : Few L p B) :
    Few (permute τ L) r B := by
  apply Few.of_used
  intro u hu
  obtain ⟨e,_,rfl⟩ := mem_image.mp hu
  rw [h.fibre ht]
  exact he _

end Turaudit.Small
