module

public import Audit.CubicUniform
public import Audit.RateExtract

/-! One extraction changes all data in the counterexample sequence at the same indices. No constants are selected again. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect Filter PowScale
open scoped Classical
variable {X E Y : ℕ → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)]
    {b : Base} {a m R φ : ℕ → ℕ}
    {ha : ∀ i, R0.Legal (a i)} {F : ∀ i, E i → Y i → Prop}
    {G : ∀ i, SimpleGraph (X i)} {D : ∀ i, Pairing.Board (X i) (X i)}

theorem Physical.subseq (h : Physical ha F G D b m R) (hp : StrictMono φ) :
    Physical (fun i => ha (φ i)) (fun i => F (φ i)) (fun i => G (φ i)) (fun i => D (φ i))
      (b.sub hp) (m ∘ φ) (R ∘ φ) := by
  exact ⟨hp.tendsto_atTop.eventually h.valid,⟨h.len.grows.comp hp.tendsto_atTop,h.len.slow.subseq hp⟩,
    h.size.subseq hp,h.blocks.subseq hp,h.colours.subseq hp,h.constants.subseq hp,h.degrees.subseq hp⟩

end Turaudit.Cubic
