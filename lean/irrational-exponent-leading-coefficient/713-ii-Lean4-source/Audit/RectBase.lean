module

public import Audit.LocalBox
public import Audit.NeighbourRule

/-! Rectangular incidence tables. Both sorts live in the ordinary host.
Only the physical tables require disjoint supports. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
abbrev Reln (W : Type*) := W → W → Prop
def rev {W : Type*} (J : Reln W) : Reln W := fun y x => J x y

variable {W : Type*} [Fintype W] (J : Reln W)
def nb (x : W) := univ.filter (J x)
def deg (x : W) := (nb J x).card
def rows := univ.filter fun x => 0 < deg J x
def order := (rows J).card
def edges := ∑ x, deg J x

def support2 := rows J ×ˢ rows J

def common (x y : W) := univ.filter fun z => J x z ∧ J y z
def code (p : W × W) := univ.filter fun z => p.1 ≠ p.2 ∧ J p.1 z ∧ J p.2 z
def paths := ∑ p, (code J p).card
def cycles := ∑ p, (code J p).offDiag.card
def cubic := ∑ p, (code J p).card^3

omit [Fintype W] in
theorem rev_rev : rev (rev J)=J := rfl

theorem in_nb {x y : W} : y ∈ nb J x ↔ J x y := by simp [nb]
theorem in_common {x y z : W} : z ∈ common J x y ↔ J x z ∧ J y z := by simp [common]
theorem in_code {x y z : W} : z ∈ code J (x,y) ↔ x≠y ∧ J x z ∧ J y z := by simp [code]
theorem in_rows {x : W} : x ∈ rows J ↔ 0 < deg J x := by simp [rows]

theorem row {x y : W} (h : J x y) : x ∈ rows J :=
  (in_rows J).mpr (card_pos.mpr ⟨y,(in_nb _).mpr h⟩)

theorem col {x y : W} (h : J x y) : y ∈ rows (rev J) := row _ h

theorem deg_zero {x : W} (h : x ∉ rows J) : deg J x=0 :=
  Nat.eq_zero_of_not_pos (fun he => h ((in_rows _).mpr he))

theorem common_diag (x : W) : common J x x=nb J x := by ext;simp [common,nb]

theorem common_off {x y : W} (h : x≠y) : common J x y=code J (x,y) := by
  ext; simp [common,code,h]

theorem code_diag (x : W) : code J (x,x) = ∅ := by simp [code]

theorem common_le (x y : W) : (common J x y).card ≤ deg J x :=
  card_le_card fun _ h => (in_nb _).mpr ((in_common _).mp h).1

theorem code_le (p : W × W) : (code J p).card ≤ deg J p.1 :=
  card_le_card fun _ h => (in_nb _).mpr (mem_filter.mp h).2.2.1

theorem code_eq_empty {p : W × W} (hp : p ∉ support2 J) : code J p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  have h := (mem_filter.mp hz).2
  exact hp (mem_product.mpr ⟨row J h.2.1,row J h.2.2⟩)

theorem edges_rows : edges J = ∑ x ∈ rows J, deg J x := by
  exact (sum_subset (subset_univ _) (fun x _ hx => deg_zero _ hx)).symm

theorem edges_rev : edges (rev J)=edges J := by
  exact Count.exchange univ univ (rev J) |>.symm

theorem deg_order (x : W) : deg J x ≤ order (rev J) :=
  card_le_card fun _ h => col _ ((in_nb _).mp h)

theorem edges_cap {H : ℕ} (h : ∀ x, deg J x ≤ H) : edges J ≤ order J * H := by
  rw [edges_rows]
  exact sum_le_card_nsmul _ _ _ (fun x _ => h x)

theorem simple : edges J ≤ order J * order (rev J) := edges_cap _ (deg_order J)

structure Inside (G : SimpleGraph W) (J : Reln W) : Prop where
  adj : ∀ x y, J x y → G.Adj x y
  apart : Disjoint (rows J) (rows (rev J))

variable {J} {G : SimpleGraph W} {I : Reln W}

theorem Inside.dual (h : Inside G J) : Inside G (rev J) :=
  ⟨fun _ _ e => (h.adj _ _ e).symm,h.apart.symm⟩

theorem deg_mono (h : ∀ x y, I x y → J x y) (x : W) : deg I x ≤ deg J x :=
  card_le_card fun _ e => (in_nb _).mpr (h _ _ ((in_nb _).mp e))

theorem rows_mono (h : ∀ x y, I x y → J x y) : rows I ⊆ rows J :=
  fun x hx => (in_rows _).mpr (((in_rows _).mp hx).trans_le (deg_mono h x))

theorem Inside.sub (h : Inside G J) (s : ∀ x y, I x y → J x y) : Inside G I :=
  ⟨fun x y hx => h.adj x y (s _ _ hx),h.apart.mono (rows_mono s) (rows_mono (fun _ _ => s _ _))⟩

theorem Inside.ne (h : Inside G J) {x y i j : W} (hx : J x i) (hy : J y j) : x ≠ j :=
  fun e => disjoint_left.mp h.apart (row J hx) (e.symm ▸ col J hy)

end Turaudit.Rect
