module

public import Audit.ReadoutPell

/-! A zero projection in each realizing model is pulled back by comparing with the actual recovered projection. Pullback of an arbitrary existential solution is never assumed. -/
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

include hc hb in
theorem pull_zero (he : Eigen t.σ g)
    (h : Proves k t n (fun p => Proj p.lab.t.σ (p.v g) (p.v x) 0))
    (hn : n≤900) : Proj t.σ g x 0 := by
  obtain ⟨z,hz,hi⟩ := he.2
  let v := z*average t.σ (x/z)
  have hp : Proj t.σ g x v := projection (regular hc hb) he hz hi x
  have hu := (h.both (proj k hp)).both ((eigen k he).both (fields k t).zero)
  have hv : v=0 := by
    refine (fields k t).reflect hc (hu.map ?_) (by omega)
    intro p hh
    exact (unique p.lab.order.regular hh.2.1 hh.1.2 hh.1.1).trans hh.2.2.symm
  rw [←hv]
  exact hp

theorem below (a : Spectrum t.σ) (hx : x∈t.S) (hne : a≠dest hc hb)
    (he : number hc hb a+number hc hb (dest hc hb/a)=number hc hb (dest hc hb)) :
    Proj t.σ (root t.σ a) x 0 := by
  let l := dest hc hb
  let f := number hc hb
  let g := fields k t
  have hn : root t.σ a≠t.h.target := fun e => hne (root_inj t.σ (show root t.σ a=root t.σ l from e))
  have ht := (((number_read hc hb a).both (number_read hc hb (l/a))).both
    (target_read hc hb)).both (((eigen k (root_eigen a)).both (row k hx)).both
      ((g.ne hn).both ((g.add (f a) (f (l/a))).both (g.div t.h.target (root t.σ a)))))
  refine pull_zero hc hb (root_eigen a) (ht.map ?_) (by decide)
  intro p h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,⟨hg,hx'⟩,hn',ha,hd⟩ := h
  rw [p.target] at hn' hd
  apply p.lab.rows.missing _ hx'.1 _ hg hn'
  rw [root_div,show root t.σ l=t.h.target from rfl,hd] at h₂
  rw [←h₁,←h₂,←h₃]
  exact ha.symm.trans (congrArg p.v he)

theorem low_index {i d : ℕ} (hx : x∈t.S) (hd : d<Fintype.card (Spectrum t.σ))
    (ht : (generator hc hb)^d=dest hc hb) (hi : i<d) :
    Proj t.σ (root t.σ ((generator hc hb)^i)) x 0 := by
  rw [←full_order hc hb] at hd
  have he := (Reading.wrap (rules hc hb) (Reading.order_nonzero _
    (spectrum_ne (regular hc hb))) (hi.trans hd) hd).mpr hi.le
  rw [ht] at he
  apply below hc hb _ hx _ he
  rw [←ht]
  intro H
  exact hi.ne (pow_injOn_Iio_orderOf (hi.trans hd) hd H)

end Turaudit.Readout
