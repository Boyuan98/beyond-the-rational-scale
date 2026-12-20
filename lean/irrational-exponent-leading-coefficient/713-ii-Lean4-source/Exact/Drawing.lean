module

public import Exact.Rule

/-! Read the physical table in an arbitrary incidence representation. No nonincidences are assumed, and local injectivity on each neighbourhood is enough. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors Boards PG Module
open scoped Classical


variable {W R : Type} [Field R] {G : SimpleGraph W}
structure Drawing (G : SimpleGraph W) (R : Type) [Field R] where
  v : W → Vec R
  nz : ∀ x, v x ≠ 0
  inc : ∀ {x y}, G.Adj x y → v x ⬝ᵥ v y=0
  sep : ∀ {x y z}, G.Adj x z → G.Adj y z → x≠y → ¬Rel (v x) (v y)

namespace Drawing
variable (D : Drawing G R) {x y a b : W}

def form (y : W) : Dual R (Vec R) := toForm R (D.v y)

theorem hit (h : G.Adj x a) : D.form a (D.v x)=0 := D.inc h.symm

theorem off (h : G.Adj x a) (h' : G.Adj y a) (ht : G.Adj x b)
    (hne : x≠y) (hn : a≠b) : D.form b (D.v y)≠0 := by
  intro he
  have hv := cross_ne (D.nz x) (D.nz y) (D.sep h h' hne)
  have ha := Vectors.join hv (D.nz a) (D.inc h) (D.inc h')
  have hb := Vectors.join hv (D.nz b) (D.inc ht) (by rw [dotProduct_comm];exact he)
  exact D.sep h.symm ht.symm hn (ha.symm.trans hb)

theorem dim (R : Type) [Field R] : finrank R (Vec R)=3 := by simp [Vec]

variable [Fintype W] {s : UnitScale} {q : ℕ} {T : Tables s G q}

structure Aligned (D : Drawing G R) (T : Tables s G q) (H : PG.Axes R (Vec R)) : Prop where
  v : H.v=D.v T.P.v
  d : H.d=D.form (T.frame .D)
  a : ∀ x, H.a x=0 ↔ D.form (T.frame .A) x=0
  b : ∀ x, H.b x=0 ↔ D.form (T.frame .B) x=0
  c : ∀ x, D.form (T.frame .C) x=H.a x+H.b x

theorem chart (T : Tables s G q) (a : W) (ha : a ∈ T.indices .A) :
    ∃ H, D.Aligned T H := by
  obtain ⟨hA,hB,hC,ho,hd,hvo,_⟩ := T.base
  have hx := Tables.on_frame ha
  have hx' := (Tables.not_special ha).1.symm
  have f := T.frame_inj
  let H₀ : PG.Axes R (Vec R) :=
    ⟨D.form (T.frame .A),D.form (T.frame .B),D.form (T.frame .D),
     D.v T.P.v,D.v T.B.origin,D.v a,D.hit hA,D.hit hB,
     D.off ho hB hd hvo.symm (f.ne (by decide)),
     D.off hB ho hA hvo (f.ne (by decide)),D.hit ho,D.hit hd,D.hit hx,
     D.off hA hx hB hx' (f.ne (by decide))⟩
  obtain ⟨H,hv,hd',ha',hb',hc⟩ := PG.normalize H₀ (dim R) (D.form (T.frame .C))
    (D.hit hC) (D.off hB ho hC hvo (f.ne (by decide))) (D.off hA hx hC hx' (f.ne (by decide)))
  exact ⟨H,hv,hd',ha',hb',hc⟩

end Drawing
end Turaudit.Exact
