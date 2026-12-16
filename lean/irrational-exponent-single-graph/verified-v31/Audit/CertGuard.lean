module

public import Audit.CertScript

/-! Compilation of a forest and all its coordinate calculations into one test, with explicit arithmetic bounds. One global denominator guard is present even in an empty batch. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Certificate
open Finset Compare Symbols ForestFill Vectors Matrix
open scoped Classical
open SimpleGraph Boards LeafSupply Catalog
variable {W : Type} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale} {T : Tables s G q}
    {N h : ℝ} {a : W} {C : Set Model} {m n : ℕ}
    {p : Routing.Plan (Routing.comp T K N) N} {V : Finset (↥p.W)}
variable {r : Region C m p h V}
variable {I P L : Type}
variable {d : Plot r I P L}
variable [Fintype I] (d : Plot r I P L) (S : Finset (Atom (↥p.W)))
variable {b : ℕ}

def Twig.check (z : Twig r) (w : World (↥p.W)) :=
  via (val r.D w) z.vec=leafLine
    ((w.X z.b.val-w.X z.c.val)/diff w (base r.D))
    ((w.X z.b.val-w.X (base r.D).2.val)/diff w (base r.D))

def Fork.check (z : Fork r) (w : World (↥p.W)) :=
  (∀ i, (z.arm i).check w) ∧ via (val r.D w) z.vec=
    via (val r.D w) (z.arm false).vec ⨯₃ via (val r.D w) (z.arm true).vec

theorem Twig.cost (z : Twig r) : Cost p.f 2560 z.check :=
  (leaf_cost r.D z.b z.c).map (fun _ hh => hh.2)

theorem Fork.cost (z : Fork r) : Cost p.f 14309 z.check := by
  have h₁ := Cost.each (A:=fun i => (z.arm i).check) (fun i => (z.arm i).cost)
  rw [Fintype.card_bool] at h₁
  exact h₁.both (cross_cost r.D (z.arm false).vec (z.arm true).vec)

def Plot.check (w : World (↥p.W)) :=
  diff w (base r.D)≠0 ∧ ∀ i, (d.z i).check w

theorem Plot.cost : Cost p.f (1+Fintype.card I*14309) d.check :=
  (nz p.f (base_ne r.D)).both (Cost.each (A:=fun i => (d.z i).check) (fun i => (d.z i).cost))

variable [Fintype P] [Fintype L]

structure Small (I P L : Type) [Fintype I] [Fintype P] [Fintype L] (b : ℕ) : Prop where
  indices : Fintype.card I ≤ 3*b+4
  points : Fintype.card P ≤ 3*b+4
  lines : Fintype.card L ≤ b+2

theorem Plot.passes (hc : Enough m N b) (hs : Small I P L b)
    (hS : S.card≤400000*(b+1)) : Pass C (d.script S) := by
  apply r.allows _ _ _ _ _ _ _ (d.occurs S)
  have hm := hc.budget
  have hi := hs.indices
  have hp := hs.points
  have hl := hs.lines
  have hn := d.card S
  exact packed_within _ _ _ (by omega) (by omega)
    (by rw [Fintype.card_prod,Fintype.card_bool];omega) (by omega) (by omega)

end Turaudit.Certificate
