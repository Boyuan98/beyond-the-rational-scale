module

public import Audit.RectSamples
public import Audit.RectExceptions

/-! The two prescribed rows, their witness, two bases and the remaining incidence determine the record. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W U V : Type*} [Fintype W] {J : Reln W} {A K B H D : ℕ}
  {M : Glue.Block U V} {G : SimpleGraph W} {T : Finset (Record W)}

def collision (J : Reln W) (B : ℕ) (t : Record W) (a b : Option Bool) :=
  a≠b ∧ t.1.w ∉ thin J B (Low.point t.1 a) (Low.point t.1 b)

omit [Fintype W] in
theorem record_eq {t u : Record W} {a b c : Option Bool}
    (hw : t.1.w=u.1.w) (ha : Low.point t.1 a=Low.point u.1 a)
    (hb : Low.point t.1 b=Low.point u.1 b) (hc : Low.point t.1 c=Low.point u.1 c)
    (ea : t.2 a=u.2 a) (eb : t.2 b=u.2 b) (ec : t.2 c=u.2 c)
    (all : ∀ j, j=a ∨ j=b ∨ j=c) : t=u := by
  apply Prod.ext (Low.move_eq hw ha hb hc all)
  funext j
  rcases all j with rfl|rfl|rfl <;> assumption

theorem incidence {t : Record W} (ht : t ∈ records M G K J A) (a : Option Bool) :
    t.1.w ≠ t.2 a ∧ J (Low.point t.1 a) t.1.w ∧ J (Low.point t.1 a) (t.2 a) :=
  ((in_links _ _).mp ((in_records.mp ht).1 a)).2

theorem bad_row (hH : ∀ i, deg (rev J) i ≤ H) (hD : ∀ x, deg J x ≤ D)
    (a b : Option Bool)
    (hT : ∀ t ∈ T, t ∈ records M G K J A ∧ collision J B t a b) :
    T.card ≤ (edges J + excess J B)*(H*D^3) := by
  by_cases hab : a=b
  · rw [eq_empty_of_forall_notMem (fun t ht => (hT t ht).2.1 hab),card_empty]
    exact Nat.zero_le _
  obtain ⟨c,hc⟩ := Low.third a b hab
  apply le_trans _ (Nat.mul_le_mul_right _ (irregular_card J B))
  apply FinCount.upper (f:=fun t => ((Low.point t.1 a,Low.point t.1 b),t.1.w))
  · intro t ht
    obtain ⟨h,_,hs⟩ := hT _ ht
    exact irregular_mem _ _ (incidence h a).2.1 (incidence h b).2.1 hs
  rintro ⟨⟨x,y⟩,i⟩ _
  rw [show H*D^3=D*(D*(H*D)) by ring]
  apply le_trans _ (Nat.mul_le_mul (hD x) (Nat.mul_le_mul (hD y)
    (links_bound (A:=A) hH hD i)))
  rw [deg,deg,← card_product,← card_product]
  apply card_le_card_of_injOn (fun t => (t.2 a,t.2 b,t.2 c,Low.point t.1 c))
  · intro t ht
    obtain ⟨hh,he,hj⟩ := (FinCount.mem.mp ht).imp_right Prod.mk.inj
    have hr := (hT t hh).1
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    subst x y i
    exact mem_product.mpr ⟨(in_nb _).mpr (incidence hr a).2.2,
      mem_product.mpr ⟨(in_nb _).mpr (incidence hr b).2.2,(in_records.mp hr).1 c⟩⟩
  · intro t ht u hu he
    obtain ⟨hp,hw⟩ := Prod.mk.inj ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hu).2.symm)
    obtain ⟨hx,hy⟩ := Prod.mk.inj hp
    obtain ⟨ea,ee⟩ := Prod.mk.inj he
    obtain ⟨eb,eq⟩ := Prod.mk.inj ee
    obtain ⟨ec,hz⟩ := Prod.mk.inj eq
    exact record_eq hw hx hy hz ea eb ec hc

end Turaudit.Rect
