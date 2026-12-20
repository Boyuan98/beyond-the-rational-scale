module

public import Audit.PickTrim
public import Audit.RateChoose

/-! From oriented four-cycle menus in a triangle-free physical host to a contradiction. All colours, witnesses and pairing multiplicities are produced internally. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {D : ∀ i, Board (X i) (X i)} {Γ : ∀ i, Finset (Square (X i))}
    {L : ∀ i, X i → X i → Finset (X i × X i)} {S : ∀ i, Finset (Step (X i))}
    {B g K P d w : ℕ → ℕ} {r s κ e G t a : ℝ}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {A : ∀ i, Finset (X i × X i)} {q : ℕ → ℕ}

theorem impossible (h : Selected b D Γ L B g r s κ e G A q)
    (hv : Physical hn F J D b m R)
    (hy : ∀ᶠ i in atTop, ∀ v, ∀ x ∈ (D i).N v, ∀ y ∈ (D i).N v, ¬(J i).Adj x y) :
    False := by
  let Z i := pool (hn i) (J i) (4*blockSize hn F i) (L i) (A i)
  have hs : ∀ᶠ i in atTop, ∀ u ∈ Z i, Action (L i) u ∧ Safe (hn i) (J i) (4*blockSize hn F i) u :=
    Eventually.of_forall fun _ _ hu => pool_ok hu
  obtain ⟨K,hk,hz⟩ := Pick.trim h hv hs (supply h hv)
  let T i := (Z i).filter (Narrow (D i) (K i))
  have he : ∀ᶠ i in atTop, ∃ U : Finset (Step (X i)), U ⊆ T i ∧
      (T i).card ≤ U.card*8^(4*blockSize hn F i+7) ∧
      ∃ C red, ∀ u ∈ U, Shield (hn i) (J i) (4*blockSize hn F i) C red u := by
    filter_upwards [h.menus,hv.valid,hs] with i hi hv' hs'
    exact palette hi hv'.2.2.1 fun u hu => hs' u (mem_filter.mp hu).1
  obtain ⟨U,hu⟩ := selectEventually he
  have ha : Samples hn F J D L U K := by
    refine ⟨hy,?_,hu.mono (fun _ hi => hi.2.2)⟩
    filter_upwards [hu,hs] with i hi hs'
    intro u h₀
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hi.1 h₀)
    exact ⟨(hs' _ h₁).1,h₂⟩
  apply Steps.impossible h.toInitial hv ha hk
  apply hz.div _ (colours_upper hv) (by simp)
  filter_upwards [hu] with i hi
  exact hi.2.1.trans_eq (mul_comm _ _)

end Turaudit.Pick
