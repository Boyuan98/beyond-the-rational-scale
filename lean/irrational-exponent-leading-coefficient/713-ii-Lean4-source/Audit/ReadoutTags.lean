module

public import Audit.ReadoutTransfer

/-! The three tag coordinates remain jointly injective. The separation condition is used within each coordinate separately, so repeated entries of one column are harmless. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Readout
open Finset Local Module
open scoped Classical
variable {L : Type} [Field L] {k b n : ℕ} {σ : L ≃+* L} {g z x y u v : L}
variable {t : Table L}
variable (hc : Accepts k t b) (hb : 1000≤b)

theorem Row.tag {a : Probe k t} (h : Row x a) (i : Fin 3) :
    a.v ((t.row x).tag i)=(a.lab.t.row (a.v x)).tag i :=
  congrFun (congrArg Entry.tag h.2) i

theorem Row.numerator {a : Probe k t} (h : Row x a) :
    a.v (t.row x).u=(a.lab.t.row (a.v x)).u := congrArg Entry.u h.2

theorem Row.denominator {a : Probe k t} (h : Row x a) :
    a.v (t.row x).v=(a.lab.t.row (a.v x)).v := congrArg Entry.v h.2

include hc hb

theorem tag_inj (hx : x∈t.S) (hy : y∈t.S) (he : (t.row x).tag=(t.row y).tag) : x=y := by
  refine (fields k t).reflect hc (((row k hx).both (row k hy)).map ?_) (by omega)
  intro a h
  apply a.lab.rows.labels _ h.1.1 _ h.2.1
  funext i
  rw [←h.1.tag i,←h.2.tag i,he]

theorem tag_separate (hx : x∈t.S) (hy : y∈t.S) {i : Fin 3}
    (hn : (t.row x).tag i≠(t.row y).tag i) :
    ¬Proj t.σ 1 (((t.row y).tag i-(t.row x).tag i)^2) 0 := by
  intro he
  let g := fields k t
  have h₁ := ((row k hx).both (row k hy)).both ((proj k he).both (g.ne hn))
  have h₂ := (g.zero.both g.one).both
    ((g.sub ((t.row y).tag i) ((t.row x).tag i)).both (g.square ((t.row y).tag i-(t.row x).tag i)))
  obtain ⟨a,⟨⟨h₁,h₂⟩,hp,hn'⟩,⟨hz,ho⟩,hs,hq⟩ := (h₁.both h₂).realize hc (by omega)
  rw [h₁.tag,h₂.tag] at hn'
  rw [ho,hq,hs,hz,h₁.tag,h₂.tag] at hp
  exact a.lab.rows.separate _ h₁.1 _ h₂.1 i hn' hp

theorem outside (hx : x∈t.S) : t.σ x≠x := by
  intro he
  obtain ⟨a,h₁,h₂⟩ := ((row k hx).both (fixed k he)).realize hc (by omega)
  exact a.lab.rows.outside _ h₁.1 h₂

end Turaudit.Readout
