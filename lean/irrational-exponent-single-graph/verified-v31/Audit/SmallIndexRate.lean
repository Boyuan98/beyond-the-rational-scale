module

public import Audit.SmallClass
public import Audit.RateAll

/-! Extract all six frequencies on the same sequence. Empty fibres never contribute to the support estimates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R g m : ℕ → ℕ} {r t : ℝ}
    {S P : Slot → ℕ → ℕ} {h d : Slot → ℝ} {τ : Slot → Slot}
variable {c : ∀ i, Class (X i)}

theorem Levels.rate (hc : ∀ i, Levels (L i) (c i)) (hl : Rate b (fun i => (L i).card) t) :
    Rate b (fun i => (c i).1.card) t := by
  refine ⟨hl.hi.sub (Eventually.of_forall fun i => card_le_card (hc i).inside),?_⟩
  exact hl.lo.div (Eventually.of_forall (fun i => (hc i).count)) (hl.hi.bins.pow 6) (by simp)

theorem Levels.extract (hc : ∀ i, Levels (L i) (c i)) (hl : Rate b (fun i => (L i).card) t) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (h d : Slot → ℝ),
      (∀ a, Rate (b.sub hφ) (fun i => (c (φ i)).2.1 a) (h a)) ∧
        ∀ a, Rate (b.sub hφ) (fun i => (c (φ i)).2.2 a) (d a) := by
  let f : Bool × Slot → ℕ → ℕ := fun z i =>
    if z.1 then (c i).2.1 z.2 else (c i).2.2 z.2
  have hs : ∀ z, UpperRate b (f z) t := by
    rintro ⟨k,a⟩
    apply hl.hi.charge (j:=2)
    filter_upwards [(Levels.rate hc hl).lo.pos] with i hi
    cases k
    · exact ((hc i).two a).upper (card_pos.mp hi)
    · exact ((hc i).one a).upper (card_pos.mp hi)
  have hp : ∀ z, ∀ᶠ i in atTop, 0<f z i := by
    rintro ⟨k,a⟩
    apply Eventually.of_forall
    intro i
    cases k
    · exact ((hc i).two a).pos
    · exact ((hc i).one a).pos
  obtain ⟨φ,hφ,r,hr⟩ := extractAll hs hp
  exact ⟨φ,hφ,fun a => r (true,a),fun a => r (false,a),
    fun a => hr (true,a),fun a => hr (false,a)⟩

end Turaudit.Small
