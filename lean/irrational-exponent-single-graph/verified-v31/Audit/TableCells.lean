module

public import Audit.TableRoles

/-! Every abstract edge in either extracted book is an observation in the actual host. The chosen colour and endpoints have the requisite frame roles. -/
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

def side (i : Bool) : Wire.Frame := if i then .D else .C

theorem Tables.cell (h : (T.book i).edge x a) :
    T.used (a,x,(T.book i).ink x a) (T.both.wit i x a) := by
  obtain ⟨hj,hx,ha⟩ := T.both.cell i h
  refine ⟨i,hj,Prod.ext ha (Prod.ext hx rfl)⟩

theorem Tables.seen (h : (T.book i).edge x a) : (a,x,(T.book i).ink x a) ∈ T.physical.tab :=
  ⟨_,Tables.cell h⟩

theorem Tables.roles (h : (T.book i).edge x a) :
    a ∈ T.indices .A ∧ x ∈ T.indices .B ∧ (T.book i).ink x a ∈ T.indices (side i) := by
  obtain ⟨hj,hx,ha⟩ := T.both.cell i h
  have hp := T.both.sub i hj
  exact ⟨Tables.index_mem.mpr ⟨_,hp,ha⟩,Tables.index_mem.mpr ⟨_,hp,hx⟩,
    Tables.index_mem.mpr ⟨_,hp,by cases i <;> rfl⟩⟩

theorem Tables.degree (T : Tables s G q) (i : Bool) (hx : x ∈ T.X) :
    s.M 1 801 ≤ ((T.book i).support x).card := T.both.degree i hx

theorem Tables.right (hx : x ∈ T.X) : x ∈ T.indices .B := by
  obtain ⟨a,ha⟩ := card_pos.mp ((s.pos _ _).trans_le (T.degree false hx))
  exact (Tables.roles (Latin.mem.mp ha)).2.1

theorem Tables.ordinary_degree :
    ((T.book i).support x).card ≤ G.degree (T.frame .A) :=
  (card_le_card (show (T.book i).support x ⊆ T.indices .A from
    fun _ he => (Tables.roles (Latin.mem.mp he)).1)).trans (T.index_bound .A)

end Turaudit.Boards
