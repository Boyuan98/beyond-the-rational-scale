module

public import Audit.ReadoutTransfer

/-! Recover the five constants and rule out a spurious target without a nonzero eigenvector. Surjectivity of an injective map on a finite field replaces a dimension calculation here. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}
variable (hc : Accepts k t b) (hb : 1000≤b)

theorem has_eigen [Finite L] (hf : σ g=g) (h : ¬Proj σ g x 0) : Eigen σ g := by
  refine ⟨hf,?_⟩
  by_contra! hn
  have hi : Function.Injective (fun y => σ y-g*y) := by
    intro y z he
    by_contra hh
    apply hn (y-z) (sub_ne_zero.mpr hh)
    rw [map_sub,mul_sub]
    change σ y-g*y=σ z-g*z at he
    linear_combination he
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hi x
  exact h ⟨by simp,y,by rw [sub_zero];exact hy.symm⟩

include hc hb

theorem regular : ¬∃ y, t.σ y-y=1 := by
  rintro ⟨y,he⟩
  obtain ⟨a,hi,hs,ho⟩ := ((image k t y).both
    (((fields k t).sub (t.σ y) y).both (fields k t).one)).realize hc (by omega)
  apply a.lab.order.regular
  exact ⟨a.v y,by rw [hi,←hs,he,ho]⟩

theorem gfix : t.σ t.h.g=t.h.g := by
  apply (fields k t).reflect hc ((image k t t.h.g).map ?_) (by omega)
  intro a ha
  rw [←ha,a.gen,a.lab.order.gfix]

theorem target_fix : t.σ t.h.target=t.h.target := by
  apply (fields k t).reflect hc ((image k t t.h.target).map ?_) (by omega)
  intro a ha
  rw [←ha,a.target,a.lab.order.target.1]

theorem gne : t.h.g≠1 := by
  intro he
  obtain ⟨a,ha⟩ := (fields k t).one.realize hc (by omega)
  exact a.lab.order.gne (by rw [←a.gen,he,ha])

theorem tne : t.h.target≠1 := by
  intro he
  obtain ⟨a,ha⟩ := (fields k t).one.realize hc (by omega)
  exact a.lab.order.tne (by rw [←a.target,he,ha])

theorem zne : t.h.z≠0 := by
  intro he
  obtain ⟨a,ha⟩ := (fields k t).zero.realize hc (by omega)
  exact a.lab.order.zne (by rw [←a.zed,he,ha])

theorem z_eigen : t.σ t.h.z=t.h.g*t.h.z := by
  refine (fields k t).reflect hc (((image k t t.h.z).both
    ((fields k t).mul t.h.g t.h.z)).map ?_) (by omega)
  intro a ha
  rw [←ha.1,ha.2,a.gen,a.zed,a.lab.order.eigen]

theorem g_eigen : Eigen t.σ t.h.g :=
  ⟨gfix hc hb,t.h.z,zne hc hb,z_eigen hc hb⟩

theorem target_eigen [Finite L] : Eigen t.σ t.h.target := by
  apply has_eigen (x:=t.h.a) (target_fix hc hb)
  intro hp
  obtain ⟨a,hh,ha⟩ := ((proj k hp).both (fields k t).zero).realize hc (by omega)
  rw [a.target,a.a0,ha] at hh
  exact a.lab.order.active _ a.lab.order.target hh

theorem active (he : Eigen t.σ g) : ¬Proj t.σ g t.h.a 0 := by
  intro hp
  obtain ⟨a,hh,he',ha⟩ := ((proj k hp).both ((eigen k he).both
    (fields k t).zero)).realize hc (by omega)
  rw [a.a0,ha] at hh
  exact a.lab.order.active _ he' hh

end Turaudit.Readout
