module

public import Audit.ReadoutCode

/-! The logarithmic derivative identity is required one base point at a time. All three projections in each test use the same model, along with the same coordinates u and v from the given row. -/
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

theorem trace_test (hx : x∈t.S) (hy : t.σ y=y) :
    average t.σ (y-x)⁻¹ * (1+average t.σ ((t.row x).v/(y-t.h.z))) =
      average t.σ ((t.row x).u/(y-t.h.z)) := by
  let g := fields k t
  let z := t.h.z
  let u := (t.row x).u
  let v := (t.row x).v
  let i := average t.σ (y-x)⁻¹
  let j := average t.σ (v/(y-z))
  let l := average t.σ (u/(y-z))
  have hp := (avg_eval hc hb (y-x)⁻¹).both
    ((avg_eval hc hb (v/(y-z))).both (avg_eval hc hb (u/(y-z))))
  have hh := ((g.inv (y-x)).both (g.sub y x)).both
    ((g.sub y z).both ((g.div v (y-z)).both (g.div u (y-z))))
  have hu := ((row k hx).both (fixed k hy)).both
    (g.one.both ((g.add 1 j).both (g.mul i (1+j))))
  change i*(1+j)=l
  refine g.reflect hc ((hp.both (hh.both hu)).map ?_) (by omega)
  intro a h
  obtain ⟨⟨hi,hj,hl⟩,⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩,⟨hr,hf⟩,ho,ha,hm⟩ := h
  have hz : a.v z=a.lab.t.h.z := a.zed
  have hv : a.v v=(a.lab.t.row (a.v x)).v := hr.denominator
  have hn : a.v u=(a.lab.t.row (a.v x)).u := hr.numerator
  change Proj a.lab.t.σ 1 (a.v (y-x)⁻¹) (a.v i) at hi
  change Proj a.lab.t.σ 1 (a.v (v/(y-z))) (a.v j) at hj
  change Proj a.lab.t.σ 1 (a.v (u/(y-z))) (a.v l) at hl
  rw [h₁,h₂] at hi
  rw [h₄,h₃,hz,hv] at hj
  rw [h₅,h₃,hz,hn] at hl
  rw [hm,ha,ho]
  exact a.lab.rows.traces _ hr.1 _ hf _ _ _ hi hj hl

theorem identity (hx : x∈t.S) : Trace.Identity (fix t.σ) x t.h.z (t.row x).u (t.row x).v := by
  intro c
  apply (algebraMap (fix t.σ) L).injective
  rw [map_mul,map_add,map_one]
  exact trace_test hc hb hx (y:=c.val) c.property

theorem row_test (x : L) (hx : x∈t.S) :
    (∀ c : fix t.σ, algebraMap (fix t.σ) L c≠x) ∧
    ∃ u v, Trace.Identity (fix t.σ) x t.h.z u v := by
  refine ⟨?_,_,_,identity hc hb hx⟩
  rintro c rfl
  exact outside hc hb hx (show t.σ c.val=c.val from c.property)

end Turaudit.Readout
