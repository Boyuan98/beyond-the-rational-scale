module

public import Audit.SmallThin

/-! Reorder the three base roles while preserving their witness. Every use of an exclusion after reordering has an explicit injective map on the three positions. -/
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

def reorder (τ : Slot → Slot) (t : Single W) : Single W :=
  ⟨fun b => axis (τ (some b)) t,axis (τ none) t,t.w⟩

def permute (τ : Slot → Slot) (L : Finset (Single W)) := L.image (reorder τ)

def Closed (L : Finset (Single W)) (m : ℕ) := ∀ τ : Slot → Slot, Function.Injective τ →
  Shut (permute τ L) m

theorem axis_reorder (τ : Slot → Slot) (a : Slot) (t : Single W) :
    axis a (reorder τ t)=axis (τ a) t := by cases a <;> rfl

theorem coordinates {t u : Single W} : (∀ a, axis a t=axis a u) ↔ t.z=u.z ∧ t.r=u.r := by
  constructor
  · exact fun he => ⟨he none,funext fun b => he (some b)⟩
  · rintro ⟨hz,hr⟩ (_|b)
    · exact hz
    · exact congrFun hr b

theorem pointwise (ht : Function.Injective τ) (h : ∀ a, axis a (reorder τ t)=axis a (reorder τ u)) :
    ∀ a, axis a t=axis a u := by
  intro a
  obtain ⟨b,rfl⟩ := (Finite.injective_iff_surjective.mp ht) a
  simpa only [axis_reorder] using h b

theorem reorder_inj (ht : Function.Injective τ) :
    Function.Injective (reorder τ : Single W → Single W) := by
  intro t u he
  obtain ⟨hz,hr⟩ := coordinates.mp (pointwise ht (t:=t) (u:=u) (fun a => congrArg (axis a) he))
  have hw := congrArg Low.Step.w he
  change t.w=u.w at hw
  cases t;cases u;congr

theorem permute_size (L : Finset (Single W)) (ht : Function.Injective τ) :
    (permute τ L).card=L.card := card_image_of_injective _ (reorder_inj ht)

theorem permute_id (L : Finset (Single W)) : permute id L = L := by
  have he : (reorder id : Single W → Single W) = id := rfl
  rw [permute,he,image_id]

theorem Closed.shut (h : Closed L m) : Shut L m := by
  simpa only [permute_id] using h id Function.injective_id

theorem Closed.permute (h : Closed L m) (ht : Function.Injective τ) :
    Closed (permute τ L) m := by
  intro σ hs
  have he : (reorder σ ∘ reorder τ : Single W → Single W)=reorder (τ ∘ σ) := by
    funext u
    change (⟨fun b => axis (σ (some b)) (reorder τ u),axis (σ none) (reorder τ u),u.w⟩ :
      Single W) = _
    simp only [axis_reorder]
    rfl
  unfold Small.permute
  rw [image_image,he]
  exact h _ (ht.comp hs)

theorem Shape.permute (h : Shape L D) (ht : Function.Injective τ) :
    Shape (permute τ L) D := by
  refine ⟨?_,?_,h.pos⟩
  · intro e he f hf hz hr
    obtain ⟨e,he',rfl⟩ := mem_image.mp he
    obtain ⟨f,hf',rfl⟩ := mem_image.mp hf
    obtain ⟨h₀,h₁⟩ := coordinates.mp (pointwise ht (t:=e) (u:=f) (coordinates.mpr ⟨hz,hr⟩))
    exact congrArg _ (h.unique e he' f hf' h₀ h₁)
  · intro w a
    obtain ⟨A,ha,hc⟩ := h.choices w (τ a)
    refine ⟨A,ha,?_⟩
    intro t he hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    rw [axis_reorder]
    exact hc u hu hw

def switch (b : Bool) : Slot → Slot
  | none => some b
  | some false => none
  | some true => some (!b)

theorem switch_inj (b : Bool) : Function.Injective (switch b) := by
  rintro (_|(_|_)) (_|(_|_)) <;> cases b <;> simp [switch]

end Turaudit.Small
