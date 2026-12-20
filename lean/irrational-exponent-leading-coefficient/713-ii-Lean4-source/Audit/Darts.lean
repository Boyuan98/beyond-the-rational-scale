module

public import Audit.WalkNormalized
public import Audit.PairData

/-! Pass from an arbitrary finite set of weighted bipartite edge instances
to directed edges. Endpoints outside the support are discarded. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Darts
open Finset Pairing Walk
open scoped Classical
variable {U E L M : Type*}

structure Table (U E L M : Type*) where
  loc : Bool → E → U
  lab : E → Finset L
  tag : U → Finset M
  w : E → ℝ

variable (D : Table U E L M) (S : Finset E)

def support := choices (univ : Finset Bool) (fun b => S.image (D.loc b))
abbrev Dart := Bool × ↥S
abbrev Vert := ↥(support D S)

theorem used (x : Vert D S) : x.val.2 ∈ S.image (D.loc x.val.1) :=
  (mem_choices.mp x.property).2

def src (e : Dart S) : Vert D S :=
  ⟨(e.1,D.loc e.1 e.2),mem_choices.mpr ⟨mem_univ _,mem_image_of_mem _ e.2.property⟩⟩

def turn : Dart S ≃ Dart S where
  toFun e := (!e.1,e.2)
  invFun e := (!e.1,e.2)
  left_inv := by intro e; simp
  right_inv := by intro e; simp

def dst (e : Dart S) := src D S (turn S e)

theorem support_size : Fintype.card (Vert D S) =
    (S.image (D.loc true)).card + (S.image (D.loc false)).card := by
  rw [Fintype.card_coe,support,card_choices,Fintype.sum_bool]

theorem inhabited (hs : S.Nonempty) : Nonempty (Vert D S) := by
  obtain ⟨e,he⟩ := hs
  exact ⟨src D S (false,⟨e,he⟩)⟩

structure Valid : Prop where
  pos : ∀ e ∈ S, 0 < D.w e
  adj : ∀ e ∈ S, Disjoint (D.tag (D.loc false e)) (D.tag (D.loc true e))

def net (h : Valid D S) : Network (Vert D S) (Dart S) L M where
  lab := {
    src := src D S
    dst := dst D S
    edge := fun e => D.lab e.2
    tags := fun x => D.tag x.val.2
    adjacent := by
      rintro ⟨b,e,he⟩
      cases b
      · exact h.adj _ he
      · exact (h.adj _ he).symm }
  mass e := D.w e.2
  rev := turn S
  back₁ _ := rfl
  back₂ := by intro e; simp [dst,turn]
  back₃ _ := rfl
  back₄ _ := rfl
  nn e := (h.pos _ e.2.property).le

def billAt (b : Bool) (y : U) (q : Bool → E → Prop) :=
  ∑ e ∈ S with D.loc b e = y ∧ q b e, D.w e

theorem src_eq (x : Vert D S) (b : Bool) (e : ↥S) :
    src D S (b,e) = x ↔ b=x.val.1 ∧ D.loc b e=x.val.2 := by
  rw [Subtype.ext_iff]
  change (b,D.loc b e) = x.val ↔ _
  exact Prod.ext_iff

theorem flow (h : Valid D S) (q : Bool → E → Prop) (x : Vert D S) :
    traffic (net D S h) (fun e => q e.1 e.2) x = billAt D S x.val.1 x.val.2 q := by
  unfold traffic billAt
  rw [sum_filter,Fintype.sum_prod_type,sum_filter,
    ← sum_coe_sort S (fun e => if D.loc x.val.1 e=x.val.2 ∧ q x.val.1 e then D.w e else 0)]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_bool]
  cases ht : x.val.1 <;> simp [net,src_eq,ht]

end Turaudit.Darts
