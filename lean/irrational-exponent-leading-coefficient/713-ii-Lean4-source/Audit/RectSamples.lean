module

public import Audit.RectWitness

/-! Apply the ambient neighbour rule at an actual witness, without replacing the local relation by the whole graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {J : Reln W} {A b H D : ℕ} {G : SimpleGraph W}

def rowAt {i : W} (e : ↥(links J A i)) : W := e.val.2
def baseAt {i : W} (e : ↥(links J A i)) : W := e.val.1

theorem incident (h : Inside G J) (hH : ∀ i, deg (rev J) i ≤ H)
    (hD : ∀ x, deg J x ≤ D) (hle : D ≤ H) {i : W} (hi : i ∈ eligible J A b H) :
    Glue.Incidences G (rowAt (i:=i) (J:=J) (A:=A)) baseAt H := by
  refine ⟨fun a => h.adj _ _ ((in_links J A).mp a.property).2.2.2,
    fun u v he => Subtype.ext (Prod.ext (Prod.mk.inj he).2 (Prod.mk.inj he).1),?_,?_,?_⟩
  · intro w
    apply le_trans _ ((hD w).trans hle)
    apply card_le_card_of_injOn baseAt
    · intro p hp
      rw [← (mem_filter.mp hp).2]
      exact (in_nb _).mpr ((in_links J A).mp p.property).2.2.2
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))
  · intro w
    apply le_trans _ (hH w)
    apply card_le_card_of_injOn rowAt
    · intro p hp
      rw [← (mem_filter.mp hp).2]
      exact (in_nb _).mpr ((in_links J A).mp p.property).2.2.2
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he)
  · rw [Fintype.card_coe]
    apply le_trans _ (mem_filter.mp hi).2.2
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro w hw
    obtain ⟨e,_,rfl⟩ := mem_image.mp hw
    exact col J ((in_links J A).mp e.property).2.2.2

abbrev Record (W : Type*) := Low.Move W × Low.Frame W

def records {U V : Type*} (B : Glue.Block U V) (G : SimpleGraph W) (K : ℕ)
    (J : Reln W) (A : ℕ) : Finset (Record W) :=
  (Low.moves W ×ˢ univ).filter fun t =>
    (∀ a, (t.2 a,Low.point t.1 a) ∈ links J A t.1.w) ∧
    ¬Glue.Available B G K (Low.ends t.1)

variable {U V : Type*} {B : Glue.Block U V} {K : ℕ}

theorem in_records {t : Record W} : t ∈ records B G K J A ↔
    (∀ a, (t.2 a,Low.point t.1 a) ∈ links J A t.1.w) ∧
    ¬Glue.Available B G K (Low.ends t.1) := by
  rw [records,mem_filter,and_iff_right (mem_product.mpr ⟨Low.move_mem _,mem_univ _⟩)]

def encode (i : W) (p : ↥(links J A i) × ↥(links J A i) × ↥(links J A i)) : Record W :=
  (⟨fun b => if b then rowAt p.2.1 else rowAt p.1,rowAt p.2.2,i⟩,
    Low.list3 (baseAt p.2.2,baseAt p.1,baseAt p.2.1))

theorem encode_inj (i : W) : Function.Injective (encode (J:=J) (A:=A) i) := by
  intro p q he
  obtain ⟨he,hf⟩ := Prod.mk.inj he
  exact Prod.ext (Subtype.ext (Prod.ext (congrFun hf (some false))
    (congrFun (congrArg Low.Step.r he) false)))
    (Prod.ext (Subtype.ext (Prod.ext (congrFun hf (some true))
      (congrFun (congrArg Low.Step.r he) true))) (Subtype.ext
        (Prod.ext (congrFun hf none) (congrArg Low.Step.z he))))

def pivot (t : Record W) := t.1.w

theorem record_lower (i : W) :
    (Glue.bad3 B G K (rowAt (i:=i) (J:=J) (A:=A))).card ≤
      (FinCount.slice (records B G K J A) pivot i).card := by
  apply card_le_card_of_injOn (encode i) _ (encode_inj i).injOn
  intro p hp
  refine FinCount.mem.mpr ⟨in_records.mpr ⟨?_,(mem_filter.mp hp).2⟩,rfl⟩
  rintro (_|(_|_))
  · exact p.2.2.property
  · exact p.1.property
  · exact p.2.1.property


variable {P L : Type*} [Fintype P] [Fintype L] [Fintype U] [Fintype V] {I : P → L → Prop}

theorem record_cube (e : Glue.Edge I) (h : Inside G J) (hH : ∀ i, deg (rev J) i ≤ H)
    (hD : ∀ x, deg J x ≤ D) (hle : D ≤ H) (hf : (Glue.final (Glue.triple B) I).Free G) :
    many J A (Glue.avoidSize B I) H ^ 3 ≤
      16*order (rev J)^2 * (records B G (4*Glue.avoidSize B I) J A).card := by
  let C := records B G (4*Glue.avoidSize B I) J A
  rw [mul_comm 16,mul_assoc]
  apply (witness_cube _ _ _ _).trans
  apply Nat.mul_le_mul_left
  let S := eligible J A (Glue.avoidSize B I) H
  have hu : C.card = ∑ i, (FinCount.slice C pivot i).card :=
    FinCount.split (fun _ _ => mem_univ _)
  change _ ≤ 16*C.card
  rw [hu,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ S))
  apply sum_le_sum
  intro i hi
  have hs : 8*Glue.avoidSize B I*H < Fintype.card ↥(links J A i) := by
    rw [Fintype.card_coe]
    exact (mem_filter.mp hi).2.1
  have hx := Glue.neighbour_rule e (incident h hH hD hle hi) hf hs
  rw [Fintype.card_coe] at hx
  exact hx.trans (Nat.mul_le_mul_left _ (record_lower i))

end Turaudit.Rect
