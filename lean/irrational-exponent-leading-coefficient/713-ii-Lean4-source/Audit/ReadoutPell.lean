module

public import Audit.ReadoutCharacteristic

/-! Transfer the Pell relation as an equality inside the recovered field. The potentially long integer coefficient uses only a constant depending on k. Lifting to the integers will use the independently certified characteristic bound. -/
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

theorem target_read : Proves k t 20 (fun p =>
    p.v (number hc hb (dest hc hb))=p.lab.f p.lab.t.h.target) := by
  apply (number_read hc hb (dest hc hb)).map
  intro p hh
  rw [hh,show root t.σ (dest hc hb)=t.h.target from rfl,p.target]

theorem pell (hs : required k≤b) : pellEq k (number hc hb (dest hc hb)) (count hc hb) := by
  let d := number hc hb (dest hc hb)
  let s := count hc hb
  let c := (C k:L)
  let g := fields k t
  have ht : Proves k t 5 (fun p => p.v 2=2) := by simpa using g.nat 2
  have hz := ((target_read hc hb).both (count_read hc hb)).both
    (((g.nat (C k)).both ht).both
      (((g.square c).both ((g.square d).both (g.square s))).both
        ((g.mul (c^2) (d^2)).both ((g.mul 2 (s^2)).both (g.add (2*s^2) (c^2))))))
  unfold required at hs
  change c^2*d^2=2*s^2+c^2
  refine g.reflect hc (hz.map ?_) (by omega)
  intro p h
  obtain ⟨⟨hd,hs'⟩,⟨hc',h₂⟩,⟨h₁,h₃,h₄⟩,h₅,h₆,h₇⟩ := h
  rw [h₅,h₇,h₆,h₁,h₃,h₄,h₂]
  unfold c d s
  rw [hc',hd,hs']
  exact p.lab.order.pell

theorem target_power :
    ∃ d : ℕ, 0<d ∧ d<Fintype.card (Spectrum t.σ) ∧
      (generator hc hb)^d = dest hc hb ∧ number hc hb (dest hc hb)=(d:L) := by
  obtain ⟨d,hd,he⟩ := Reading.orbit (rules hc hb)
    (spectrum_ne (regular hc hb)) (dest hc hb)
  have hp : 0<d := by
    by_contra! hn
    have hz : d=0 := by omega
    rw [hz,pow_zero] at he
    exact tne hc hb ((congrArg (root t.σ) he.symm).trans (map_one _))
  refine ⟨d,hp,hd.trans_eq (full_order hc hb),he,?_⟩
  simpa only [he] using Reading.read_power (rules hc hb) hd

end Turaudit.Readout
