module

public import Audit.CycleExponent

/-! The large-codegree case of §14. Input is one original band in one orientation carrying enough paths. No assumption on steps, multiplicities, or a pairing graph remains. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing Cubic Filter PowScale Real Topology
open scoped Classical
variable {X : ℕ → Type*} [∀ i, Fintype (X i)] {b : Base}
variable {E Y : ℕ → Type*} [∀ i, Fintype (E i)] [∀ i, Fintype (Y i)] {n m R : ℕ → ℕ}
    {hn : ∀ i, R0.Legal (n i)} {F : ∀ i, E i → Y i → Prop}
    {J : ∀ i, SimpleGraph (X i)}
variable {φ : ℕ → ℕ} {H I : ∀ i, Reln (X i)} {a d j : ℕ → ℕ} {r s κ : ℝ}

theorem Race.winner (h : Race b J H j I a d) (hv : Ambient hn F J b m R)
    (ha : Rate b (wall ∘ a) r) (hd : Rate b (wall ∘ d) s)
    (hc : Rate b (count I a d) (4+κ)) :
    Pick.Winner b (fun i => board (I i) (a i) (d i))
      (fun i => group (I i) (a i) (d i)) r s κ := by
  refine ⟨Eventually.of_forall fun _ => panel _ _ _,hd.lo.compare (ha.hi.sub h.narrow),
    ha.lo.compare (h.wide hv),h.score hv hd.lo hc.hi,
    by linarith only [hc.lo.compare (h.path hv hd.hi)],?_,ha.hi,hd.hi,hc,?_,?_⟩
  · apply hv.degrees.sub
    filter_upwards [h.inside,hv.deg] with i hi he
    exact peak_le hi he
  · simp only [frames_eq]
    exact h.pairs hv ha.lo hd.lo hc.hi
  · simp only [marks_eq]
    exact h.budget hv ha.lo hd.lo hc.hi

theorem Race.eliminate (h : Race b J H j I a d) (hv : Ambient hn F J b m R)
    (ha : Rate b (wall ∘ a) r) (hd : Rate b (wall ∘ d) s)
    (hc : Rate b (count I a d) (4+κ)) : False := by
  apply (h.winner hv ha hd hc).impossible (hv.physical ?_)
  · filter_upwards [h.inside,hv.side] with i hi he
    intro v x hx y hy
    exact he v x y (hi.adj _ _ ((in_nb _).mp hx)) (hi.adj _ _ ((in_nb _).mp hy))
  · filter_upwards [h.inside] with i hi
    rw [underlying]
    exact hi

theorem Race.impossible (h : Race b J H j I a d) (hv : Ambient hn F J b m R) : False := by
  have hw := h.wide hv
  obtain ⟨φ,hφ,r,s,ha,hd⟩ := extract₂ hw (hw.sub h.narrow)
    (Eventually.of_forall fun _ => wall_pos _) (Eventually.of_forall fun _ => wall_pos _)
  have h₁ := h.subseq hφ
  have hv₁ := hv.subseq hφ
  obtain ⟨ψ,hψ,t,hc⟩ := (h₁.path hv₁ hd.hi).extract h₁.nonempty
  apply (h₁.subseq hψ).eliminate (κ:=t-4) (hv₁.subseq hψ) (ha.subseq hψ) (hd.subseq hψ)
  rw [show 4+(t-4)=t by ring]
  exact hc

theorem impossible (hv : Ambient hn F J b m R) (hi : ∀ᶠ i in atTop, Inside (J i) (H i))
    (hs : LowerRate b (wall ∘ j) (1/3)) (hc : LowerRate b (mass H j) 4) : False := by
  choose I a d hp using fun i => select (H i)
  exact Race.impossible (I:=I) (a:=a) (d:=d)
    ⟨hi,hs,hc,Eventually.of_forall hp⟩ hv

end Turaudit.CycleGroup
