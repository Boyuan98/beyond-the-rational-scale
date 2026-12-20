module

public import Audit.SmallFinish
public import Audit.NoMoves

/-! A colouring for one order of the three roles. The blocked set may contain the witness, but may contain none of the three base lines. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W : Type*} [Fintype W] {n K m D : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {A : Slot → W} {L P : Finset (Single W)} {τ : Slot → Slot}

structure Playable (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (A : Slot → W)
    (e : Single W) : Prop where
  attached : Low.attached G A e
  inj : Function.Injective (Low.assign A e)
  stop : ∃ B, Stops (Glue.small hn) G K (Low.ends e) B ∧ ∀ a, A a ∉ B

def Full (hn : R0.Legal n) (G : SimpleGraph W) (K : ℕ) (A : Slot → W) (e : Single W) :=
  ∀ τ : Slot → Slot, Function.Injective τ → Playable hn G K (A ∘ τ) (reorder τ e)

theorem shut_if (hl : n+1=2*(m+1)) {χ : W → Low.Tint}
    (ha : ∀ e ∈ L, Low.attached G A e) (hc : ∀ e ∈ L, Low.shading hn G K A e χ) :
    Shut L m := by
  refine ⟨A,fun v => ⟨fun _ he => (Low.painted hc he).sep,?_⟩⟩
  rw [← hl]
  exact no_loop hn (Low.panel G (fun _ he => Low.correct hc he))
    (fun _ he => Low.painted hc he) (fun _ he => Low.links ha he)
    (fun _ he => (Low.correct hc he).red_all) (fun _ he => Low.guard hc he)

theorem shut_order (hl : n+1=2*(m+1)) (h : ∀ e ∈ L, Full hn G K A e)
    (ht : Function.Injective τ) : ∃ T ⊆ L, L.card ≤ 8^(K+7)*T.card ∧ Shut (permute τ T) m := by
  have hh : ∀ t ∈ permute τ L, Playable hn G K (A ∘ τ) t := by
    intro t he
    obtain ⟨e,hh',rfl⟩ := mem_image.mp he
    exact h e hh' τ ht
  obtain ⟨χ,hχ⟩ := Low.colour_steps hn G K (A ∘ τ) (permute τ L)
    (fun t he => ⟨(hh t he).inj,(hh t he).stop⟩)
  let f := fun t => Low.shading hn G K (A ∘ τ) t χ
  let T := L.filter fun e => f (reorder τ e)
  have he : (permute τ L).filter f = permute τ T := by
    ext e
    simp only [permute,T,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨t,ht',rfl⟩,hf⟩
      exact ⟨t,⟨ht',hf⟩,rfl⟩
    · rintro ⟨t,⟨ht',hf⟩,rfl⟩
      exact ⟨⟨t,ht',rfl⟩,hf⟩
  have hs : T ⊆ L := filter_subset _ _
  refine ⟨T,hs,?_,shut_if (hn:=hn) (K:=K) (χ:=χ) (A:=A ∘ τ) (G:=G) hl ?_ ?_⟩
  · change (permute τ L).card ≤ ((permute τ L).filter f).card * 8^(K+7) at hχ
    rw [he,permute_size _ ht,permute_size _ ht,mul_comm] at hχ
    exact hχ
  · exact fun t he' => (hh t (image_mono _ hs he')).attached
  · rw [← he]
    exact fun _ h' => (mem_filter.mp h').2

end Turaudit.Small
