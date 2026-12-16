module

public import Audit.ReadoutSpectrum

/-! The values of the index function in the recovered field are obtained by two genuine projections. No comparison with all indices in any single assignment is imposed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}
variable (hc : Accepts k t b) (hb : 1000≤b)
open PlaneField
variable [Fintype L]

include hc hb

theorem exists_index (he : Eigen t.σ g) : ∃ i, Index t.σ t.h g i := by
  obtain ⟨z,hz,hi⟩ := he.2
  let a := z*average t.σ (t.h.a/z)
  let w := z*average t.σ (t.h.w/z)
  have ha : Proj t.σ g t.h.a a := projection (regular hc hb) he hz hi t.h.a
  have hw : Proj t.σ g t.h.w w := projection (regular hc hb) he hz hi t.h.w
  have hn : a≠0 := fun e => active hc hb he (e ▸ ha)
  exact ⟨w/a,a,w,ha,hw,hn,(mul_div_cancel₀ _ hn).symm⟩

def number (hc : Accepts k t b) (hb : 1000≤b) (a : Spectrum t.σ) : L :=
  (exists_index hc hb (root_eigen a)).choose

theorem number_read (a : Spectrum t.σ) :
    Proves k t 20 (fun p => p.v (number hc hb a)=p.lab.f (p.v (root t.σ a))) :=
  read k (root_eigen a) (exists_index hc hb (root_eigen a)).choose_spec

def generator (hc : Accepts k t b) (hb : 1000≤b) : Spectrum t.σ :=
  lift (g_eigen hc hb)

def dest (hc : Accepts k t b) (hb : 1000≤b) : Spectrum t.σ :=
  lift (target_eigen hc hb)

theorem number_zero : number hc hb 1=0 := by
  apply (fields k t).reflect hc (((number_read hc hb 1).both (fields k t).zero).both
    (fields k t).one |>.map ?_) (by omega)
  intro p h
  rw [h.1.1,h.1.2,map_one,h.2,p.lab.order.start]

theorem number_step (a : Spectrum t.σ) (hne : a≠(generator hc hb)⁻¹) :
    number hc hb (generator hc hb*a)=number hc hb a+1 := by
  let g := generator hc hb
  let f := fields k t
  have hneq : root t.σ a≠(t.h.g)⁻¹ := by
    rw [←show root t.σ g=t.h.g from rfl,←root_inv]
    exact fun e => hne (root_inj t.σ e)
  have hu := ((number_read hc hb (g*a)).both (number_read hc hb a)).both
    (((eigen k (root_eigen a)).both ((f.ne hneq).both (f.inv t.h.g))).both
      ((f.mul t.h.g (root t.σ a)).both ((f.add (number hc hb a) 1).both f.one)))
  refine f.reflect hc (hu.map ?_) (by omega)
  intro p h
  obtain ⟨⟨h₁,h₂⟩,⟨he,hn,hi⟩,hm,ha,ho⟩ := h
  rw [map_mul,show root t.σ g=t.h.g from rfl,hm,p.gen] at h₁
  rw [hi,p.gen] at hn
  rw [h₁,ha,h₂,ho,p.lab.order.step _ he hn]

theorem rules : Reading.Rules (generator hc hb) (number hc hb) :=
  ⟨number_zero hc hb,number_step hc hb⟩

theorem full_order : orderOf (generator hc hb)=Fintype.card (Spectrum t.σ) :=
  Reading.generator (rules hc hb) (spectrum_ne (regular hc hb))

end Turaudit.Readout
