module

public import Audit.PickUnion

/-! Encoding a step after selecting an ordered pair of its three row positions. The third position is recovered from the remaining menu entry. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pick
open Finset SimpleGraph Cubic Rect Steps High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {G : SimpleGraph W} {A : Finset (W × W)}
    {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}
    {B g q K n : ℕ} {v i : W} {hn : R0.Legal n}
variable {u t : Step W} {a b c : Option Bool}

def header (u : Step W) (a b : Option Bool) : Tri W := (u.q.v,segment u a,segment u b)
def entry (u : Step W) (a : Option Bool) := (point u a,segment u a)
def tail (a b c : Option Bool) (u : Step W) := (point u a,point u b,entry u c)
def cycle3 (a b c : Option Bool) := ∀ j, j=a ∨ j=b ∨ j=c

theorem third_position (hab : a≠b) : ∃ c, cycle3 a b c := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;>
    first | exact False.elim (hab rfl) | unfold cycle3; decide

omit [Fintype W] in
theorem recover_all (hv : u.q.v=t.q.v) (hi : u.i=t.i) (he : ∀ j, entry u j=entry t j) :
    u=t := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he none)
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj (he (some false))
  obtain ⟨h₅,h₆⟩ := Prod.mk.inj (he (some true))
  rcases u with ⟨⟨_,_,_,_⟩,_,_,_,_⟩
  rcases t with ⟨⟨_,_,_,_⟩,_,_,_,_⟩
  simp only [Steps.segment,point,base,Steps.row,ite_true,Bool.false_eq_true,ite_false] at *
  congr

omit [Fintype W] in
theorem recover (h : cycle3 a b c) (hv : header u a b=header t a b) (hi : u.i=t.i)
    (ht : tail a b c u=tail a b c t) : u=t := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj hv
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hy
  obtain ⟨ha,hs⟩ := Prod.mk.inj ht
  obtain ⟨hb,hc⟩ := Prod.mk.inj hs
  apply recover_all hx hi
  intro j
  rcases h j with rfl|rfl|rfl
  · exact Prod.ext ha h₁
  · exact Prod.ext hb h₂
  · exact hc

theorem fibre_eq (hd : distinct (header u a b)) (D : Board W W) :
    Cubic.fibre (tableOf D) (header u a b) =
      D.N u.q.v ∩ D.N (segment u a) ∩ D.N (segment u b) := by
  ext j
  unfold header at hd
  simp only [in_fibre,hd,true_and,mem_inter,and_assoc,tableOf,header]

theorem membership (h : Menus D Γ L B g A q) (ha : Action L u)
    (hs : Safe hn G K u) (hab : a≠b) :
    u.i ∈ Cubic.fibre (tableOf D) (header u a b) := by
  exact (in_fibre _).mpr ⟨row_triple h ha hs _ _ hab,h.table.witness _ _ _ _ (ha a),
    (on_short _ (h.table.line _ _ _ _ (ha a))).1,(on_short _ (h.table.line _ _ _ _ (ha b))).1⟩

def extenders (D : Board W W) (L : W → W → Finset (W × W)) (t : Tri W) (i : W) :=
  (D.N t.1 ∩ D.N t.2.1) ×ˢ (D.N t.1 ∩ D.N t.2.2) ×ˢ L t.1 i

theorem extends_at (h : Menus D Γ L B g A q) (ha : Action L u) :
    tail a b c u ∈ extenders D L (header u a b) u.i ∧
      (extenders D L (header u a b) u.i).card ≤ D.d^2*B := by
  have hu (j : Option Bool) : point u j ∈ D.N u.q.v ∩ D.N (segment u j) :=
    mem_inter.mpr ⟨h.table.point _ _ _ _ (ha j),(on_short _ (h.table.line _ _ _ _ (ha j))).2.1⟩
  have hh (j : Option Bool) := D.width_sel _ _ (h.table.chosen _ _ _ _ (ha j))
  refine ⟨mem_product.mpr ⟨hu _,mem_product.mpr ⟨hu _,ha _⟩⟩,?_⟩
  rw [extenders,card_product,card_product,sq,mul_assoc]
  exact Nat.mul_le_mul (hh a) (Nat.mul_le_mul (hh b) (h.table.budget _ _))

end Turaudit.Pick
