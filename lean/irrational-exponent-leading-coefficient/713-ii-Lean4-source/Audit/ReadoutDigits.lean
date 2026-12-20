module

public import Audit.ReadoutIndices

/-! One test reads a bounded ordinary base-s digit calculation. Its budget is independent of the order of the recovered group and the ambient extension degree. -/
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

def count (hc : Accepts k t b) (hb : 1000≤b) := number hc hb (generator hc hb)⁻¹+1

def encode (hc : Accepts k t b) (hb : 1000≤b) (a : Spectrum t.σ × Spectrum t.σ × Fin (bound k)) :=
  number hc hb a.1 + count hc hb*number hc hb a.2.1 + (a.2.2.val:L)*(count hc hb)^2

theorem count_eq : count hc hb=(Fintype.card (Spectrum t.σ) : L) :=
  (Reading.last (rules hc hb) (orderOf_pos _)).trans (congrArg Nat.cast (full_order hc hb))

theorem count_read : Proves k t 26 (fun a =>
    a.v (count hc hb)=a.lab.f a.lab.t.h.g⁻¹+1) := by
  let z := (generator hc hb)⁻¹
  let g := fields k t
  apply ((number_read hc hb z).both ((g.inv t.h.g).both
    ((g.add (number hc hb z) 1).both g.one))).map
  intro a h
  have he : root t.σ z=t.h.g⁻¹ := root_inv _
  unfold count
  rw [h.2.2.1,h.1,he,h.2.1,a.gen,h.2.2.2]

theorem encode_read (a : Spectrum t.σ × Spectrum t.σ × Fin (bound k)) :
    Proves k t (80+2*bound k) (fun p => p.v (encode hc hb a)=
      digit p.lab.f p.lab.t.h.g (p.v (root t.σ a.1)) (p.v (root t.σ a.2.1)) a.2.2) := by
  let f := number hc hb
  let S := count hc hb
  let i := a.2.2.val
  let g := fields k t
  have hu := ((number_read hc hb a.1).both (number_read hc hb a.2.1)).both
    (((count_read hc hb).both (g.nat i)).both
    (((g.mul S (f a.2.1)).both (g.square S)).both
    (((g.mul (i:L) (S^2)).both (g.add (f a.1) (S*f a.2.1))).both
      (g.add (f a.1+S*f a.2.1) ((i:L)*S^2)))))
  have hi : i<bound k := a.2.2.isLt
  apply (hu.weaken (v:=80+2*bound k) (by omega)).map
  intro p h
  obtain ⟨⟨h₁,h₂⟩,⟨hs,hn⟩,⟨hm,hq⟩,⟨hr,ha⟩,hz⟩ := h
  change p.v (f a.1+S*f a.2.1+(i:L)*S^2)=_
  rw [hz,ha,hr,hm,hq,hn]
  unfold f S
  rw [h₁,h₂,hs]
  rfl

end Turaudit.Readout
