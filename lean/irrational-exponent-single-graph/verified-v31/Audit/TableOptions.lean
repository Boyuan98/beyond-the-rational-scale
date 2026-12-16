module

public import Audit.TableCells
public import Audit.Offers

/-! The actual private positions required in §9 are supplied by the first of the two tables. This is the Opt component, before any replacement probability estimates. -/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 50000
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {s : UnitScale}
variable {T : Tables s G q} {j l x y a b z : W} {i r : Bool}

abbrev Tables.options (T : Tables s G q) (x : W) := ↥((T.book false).support x)

def Tables.coords (T : Tables s G q) (x : W) (a : T.options x) (b : Bool) :=
  if b then (T.book false).ink x a.val else a.val

theorem Tables.option_ready (hx : x ∈ T.X) {m : ℕ} (hm : m ≤ s.M 1 801) :
    Wire.Opt T.physical m T.options T.coords x := by
  have ha (a : T.options x) := Latin.mem.mp a.property
  have hb : s.M 1 801 ≤ Fintype.card (T.options x) := by
    simpa only [Tables.options,Fintype.card_coe] using T.degree false hx
  refine ⟨Tables.on_frame (Tables.right hx),Fintype.card_pos_iff.mp
    ((s.pos _ _).trans_le hb),hm.trans hb,?_,?_,?_,fun a => Tables.seen (ha a)⟩
  · rintro (_|_) a b h
    · exact Subtype.ext h
    · exact Subtype.ext ((T.book false).row (ha a) (ha b) h)
  · intro a
    have hr := Tables.roles (ha a)
    have hn := Tables.separate hr.1 hr.2.2 (by decide)
    rintro (_|_) (_|_) he
    · rfl
    · exact False.elim (hn he)
    · exact False.elim (hn he.symm)
    · rfl
  · intro a b
    have hr := Tables.roles (ha a)
    cases b
    · exact Tables.on_frame hr.1
    · exact Tables.on_frame hr.2.2

theorem Tables.charge (h : (T.book false).edge x a)
    (hz : Wire.member z (a,x,(T.book false).ink x a)) :
    (Low.excluded G 2 z (T.physical.line (a,x,(T.book false).ink x a))).card ≤ q := by
  let j := T.both.wit false x a
  obtain ⟨hj,hx,ha⟩ := T.both.cell false h
  change (Low.excluded _ _ _ (T.line _)).card ≤ q
  rw [Tables.line_eq (Tables.cell h)]
  have hu (i : Fin 3) : (Low.excluded G 2 (T.P.atLine j i) j).card ≤ q :=
    Low.few_excluded G 2 (T.P.on_line (T.B.sub (T.both.sub false hj)) i)
      (T.P.arm j (T.B.sub (T.both.sub false hj)) i).few
  change z=a ∨ z=x ∨ z=(T.book false).ink x a at hz
  change (Low.excluded G 2 z j).card ≤ q
  change T.P.atLine j 0=a at ha
  change T.P.atLine j 1=x at hx
  rcases hz with he|he|he
  · rw [he,← ha]
    exact hu 0
  · rw [he,← hx]
    exact hu 1
  · rw [he]
    exact hu 2

end Turaudit.Boards
