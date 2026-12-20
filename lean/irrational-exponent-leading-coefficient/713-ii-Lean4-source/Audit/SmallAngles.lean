module

public import Audit.SmallIncoming

/-! For an arrow u to v the pair exponent is exactly one half and the singleton exponent at u is exactly one. Two of the three arrows already locate a pivot. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
    {L : ∀ i, Finset (Single (X i))} {D R g m : ℕ → ℕ} {r t : ℝ}
    {S P : Slot → ℕ → ℕ} {h d : Slot → ℝ} {τ : Slot → Slot}

theorem Frequencies.half (f : Frequencies b L D R g m r t S P h d) :
    d none ≤ 1/2 := by
  have h₁ : d none+d (some true) ≤ h (some false) := (f.permute (switch_inj false)).spread
  have h₂ : d none+d (some false) ≤ h (some true) := (f.permute (switch_inj true)).spread
  rcases f.arrow with he|he <;> linarith

theorem Frequencies.exact_arrow (f : Frequencies b L D R g m r t S P h d) :
    (h (some false)=1 ∧ d (some true)=1/2) ∨
    (h (some true)=1 ∧ d (some false)=1/2) := by
  have hx : d (some false) ≤ 1/2 := (f.permute (switch_inj false)).half
  have hy : d (some true) ≤ 1/2 := (f.permute (switch_inj true)).half
  have h₁ := f.lower (some false)
  have h₂ := f.lower (some true)
  have ht := f.large
  rcases f.arrow with he|he
  · left;constructor <;> linarith
  · right;constructor <;> linarith

theorem Frequencies.pivot (f : Frequencies b L D R g m r t S P h d) (hh : h none=1)
    (hd : d (some false)=1/2) (he : d (some true)=1/2) : False := by
  have ht : t=2 := by linarith only [f.lower none,hh,f.large]
  subst t
  let B := fun i => P (some false) i+P (some true) i
  have hb : UpperRate b B (1/2) := (f.two _).sum (f.two _) hd.le he.le
  have hu : Pivot b L D R B (P none) (S none) g m r (d none) := by
    refine ⟨f.physical,?_,f.count,?_,f.pairs none,f.choices,f.rows,hb,
      f.two none,(f.one none).relax hh.le,f.slow⟩
    · filter_upwards [f.sizes] with i hi
      refine ⟨(hi none).1,fun c => (hi (some c)).1,?_,(hi none).2.2,(hi none).2.1⟩
      intro c
      rw [joint_as]
      apply (hi _).2.2.relax
      unfold B
      cases c
      · exact Nat.le_add_left _ _
      · exact Nat.le_add_right _ _
    · intro c
      have hh' : ∀ i, (locations (L i) (joint c)).card =
          (locations (L i) (omitAt (some (!c)))).card := fun _ => by rw [joint_as]
      simp_rw [hh']
      apply (f.pairs _).relax
      cases c <;> simp [he,hd] <;> norm_num
  exact hu.impossible f.pos f.cut (f.high none) f.half

theorem Frequencies.impossible (f : Frequencies b L D R g m r t S P h d) : False := by
  have fx := f.permute (switch_inj false)
  have fy := f.permute (switch_inj true)
  rcases f.exact_arrow with ⟨hx,hdy⟩|⟨hy,hdx⟩
  · rcases fy.exact_arrow with ⟨hz,hdx⟩|⟨_,hdz⟩
    · exact f.pivot hz hdx hdy
    · exact fx.pivot hx hdz hdy
  · rcases fx.exact_arrow with ⟨hz,hdy⟩|⟨_,hdz⟩
    · exact f.pivot hz hdx hdy
    · exact fy.pivot hy hdz hdx

end Turaudit.Small
