module

public import Audit.CertFresh

/-! Two overlapping witnesses at one point can both be compared to a third. The new witness avoids the union, which costs at most 24 entries. -/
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
variable {b : ℕ}

theorem fresh (hc : Enough m N b) (x : Pt r) (F : Finset W) (hf : F.card≤24) :
    ∃ z : Fork r, z.root=x ∧ Avoid z F := by
  obtain ⟨z,he,hg,_⟩ := supply r hc (fun _ : Unit => x) F (by rw [Fintype.card_unit];omega)
  exact ⟨z (),he (),hg ()⟩

def supportF (z : Fork r) := taken T (fun i => (z.arm i).e)

theorem smallF (z : Fork r) : (supportF z).card ≤ 12 :=
  (taken_small (f:=fun i => (z.arm i).e)).trans_eq (by simp)

theorem third (hc : Enough m N b) (x y : Fork r) :
    ∃ z : Fork r, z.root=x.root ∧ Apart z x ∧ Apart z y := by
  obtain ⟨z,he,hz⟩ := fresh hc x.root (supportF x ∪ supportF y)
    ((card_union_le _ _).trans (Nat.add_le_add (smallF x) (smallF y)))
  exact ⟨z,he,Avoid.apart (y:=x) (fun i d ha => hz i d (mem_union_left _ ha)),
    Avoid.apart (y:=y) (fun i d ha => hz i d (mem_union_right _ ha))⟩

def fixed (r : Region C m p h V) (hc : Enough m N b) (x : Pt r) :=
  (fresh hc x ∅ (by simp)).choose

theorem fixed_root (hc : Enough m N b) (x : Pt r) : (fixed r hc x).root=x :=
  (fresh hc x ∅ (by simp)).choose_spec.1

end Turaudit.Certificate
