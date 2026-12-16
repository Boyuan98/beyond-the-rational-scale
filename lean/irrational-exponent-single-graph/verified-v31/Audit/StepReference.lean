module

public import Audit.StepTier
public import Audit.StepRules

/-! A fixed pole already has many raw pairs, by two exact fibre sums and Cauchy–Schwarz on the common C choices. This is before deleting equal witnesses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} {S : Finset (Step W)} {P d w : ℕ} {u : Step W}

theorem join_slice {X Y Z : Type*} {A : Finset X} {f : X → Y} {g : X → Z} {y : Y} {z : Z} :
    FinCount.slice (FinCount.slice A f y) g z = FinCount.slice A (fun u => (f u,g u)) (y,z) := by
  ext x
  simp only [FinCount.mem,Prod.mk.injEq,and_assoc]

theorem weights (h : Levels S P d w) (hu : u ∈ S) :
    (FinCount.slice S atChoice (atChoice u)).card ≤ w ∧
      w ≤ 2*(FinCount.slice S atChoice (atChoice u)).card := by
  simpa only [children,image_id] using h.weight u hu

theorem mass_wit (h : Levels S P d w) (hu : u ∈ S) :
    d*w ≤ 4*(FinCount.slice S atWit (atWit u)).card := by
  apply mass_above (w:=2) h.choices hu
  intro c hc
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  obtain ⟨hv,he⟩ := FinCount.mem.mp hv
  rw [join_slice,← he]
  exact (weights h hv).2

theorem mass_pole (h : Levels S P d w) (hu : u ∈ S) :
    P*d*w ≤ 8*(FinCount.slice S Step.q u.q).card := by
  rw [mul_assoc]
  apply mass_above (w:=4) h.people hu
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  obtain ⟨hv,he⟩ := FinCount.mem.mp hv
  rw [join_slice,← he]
  exact mass_wit h hv

theorem raw_sub (S : Finset (Step W)) (q : Colour.Tuple W W) :
    raw (FinCount.slice S Step.q q) ⊆ High.panel (raw S) q := by
  intro e he
  have ht := mem_raw.mp he
  exact FinCount.mem.mpr ⟨mem_raw.mpr (fun b => (FinCount.mem.mp (ht b)).1),(FinCount.mem.mp (ht false)).2⟩

variable [Fintype W] {D : Board W W} {g B : ℕ}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}

theorem raw_local (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u) (hu : u ∈ S) :
    (FinCount.slice S Step.q u.q).card^2 ≤ D.d*(High.panel (raw S) u.q).card := by
  let A := FinCount.slice S Step.q u.q
  let V := D.N u.q.v ∩ D.N u.q.z
  let Q := V.image (fun c => (u.q,c))
  have hs : ∀ v ∈ A, commonKey v ∈ Q := by
    intro v hv
    obtain ⟨hv,he⟩ := FinCount.mem.mp hv
    have hz : (v.c,v.q.z) ∈ L v.q.v v.i := ha _ hv none
    have hv' : v.c ∈ D.N v.q.v ∩ D.N v.q.z :=
      mem_inter.mpr ⟨hc.point _ _ _ _ hz,(on_short D (hc.line _ _ _ _ hz)).2.1⟩
    rw [he] at hv'
    exact mem_image.mpr ⟨v.c,hv',Prod.ext he.symm rfl⟩
  have hq : Q.card ≤ D.d := card_image_le.trans (D.width_sel _ _ (hc.chosen _ _ _ _ (ha _ hu none)))
  apply le_trans (FinCount.sharing hs)
  rw [← raw_card]
  exact Nat.mul_le_mul hq (card_le_card (raw_sub _ _))

theorem baseline (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u)
    (h : Levels S P d w) (q : Colour.Tuple W W) (hq : q ∈ (retained S).image pole) :
    (P*d*w)^2 ≤ 64*D.d*(High.panel (raw S) q).card := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hq
  have hu := mem_raw.mp (mem_filter.mp he).1 false
  apply le_trans (Nat.pow_le_pow_left (mass_pole h hu) _)
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left 64 (raw_local hc ha hu)

end Turaudit.Steps
