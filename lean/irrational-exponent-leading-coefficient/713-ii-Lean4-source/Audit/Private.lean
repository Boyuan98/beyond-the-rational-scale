module

public import Audit.Resample
public import Mathlib.Data.Fintype.Card

/-! Uniform private choices. A prescribed coordinate determines its
observation, so collisions and hits to a bounded occupied set are rare.
Binary path events are allowed to share positions with one another. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Sample
open Finset Function
open scoped Classical
variable {I U Q : Type*} [Fintype I] [Fintype U]
  {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

abbrev Diff (I : Type*) := {z : I × I // z.1 ≠ z.2}

def budget (I U : Type*) [Fintype I] [Fintype U] :=
  Fintype.card (I ⊕ (Diff I ⊕ U))+1

def hits (c : ∀ i, X i → Bool → Q) (S : Finset Q) (i : I) (y : X i) :=
  ∃ b, c i y b ∈ S

def collision (c : ∀ i, X i → Bool → Q) (i j : I) (z : X i × X j) :=
  ∃ b d, c i z.1 b = c j z.2 d

variable (c : ∀ i, X i → Bool → Q)
  (key : ∀ i b, Injective (fun y => c i y b))

omit [Fintype I] [∀ i, Nonempty (X i)] in
include key in
theorem hits_card (S : Finset Q) (i : I) :
    Fintype.card {y // hits c S i y} ≤ 2*S.card := by
  let T := {y // hits c S i y}
  have witness : ∀ z : T, ∃ b, c i z.val b ∈ S := fun z => z.property
  choose b hb using witness
  let e : T → Bool × (↥S) := fun z => (b z,⟨c i z.val (b z),hb z⟩)
  have hi : Injective e := by
    intro y z h
    have he : b y = b z := congrArg Prod.fst h
    have hf : c i y.val (b y)=c i z.val (b z) := congrArg (fun u => u.2.val) h
    rw [he] at hf
    exact Subtype.ext (key i (b z) hf)
  simpa using Fintype.card_le_of_injective e hi

omit [Fintype I] [∀ i, Nonempty (X i)] in
include key in
theorem collision_card (i j : I) :
    Fintype.card {z // collision c i j z} ≤ 4*Fintype.card (X j) := by
  let T := {z // collision c i j z}
  have witness : ∀ z : T, ∃ b d, c i z.val.1 b = c j z.val.2 d := fun z => z.property
  choose b d hb using witness
  let e : T → (Bool × Bool) × X j := fun z => ((b z,d z),z.val.2)
  have hi : Injective e := by
    intro y z h
    have he : b y = b z := congrArg (fun u => u.1.1) h
    have hd : d y = d z := congrArg (fun u => u.1.2) h
    have hf : y.val.2 = z.val.2 := congrArg (fun a : (Bool × Bool) × X j => a.2) h
    refine Subtype.ext (Prod.ext (key i (b z) ?_) hf)
    change c i y.val.1 (b z)=c i z.val.1 (b z)
    rw [hb z,← he,hb y,hd,hf]
  simpa using Fintype.card_le_of_injective e hi

include key in
theorem private_ok (S : Finset Q) (a b : U → I) (ne : ∀ u, a u ≠ b u)
    (works : U → (Bool → Q) → (Bool → Q) → Prop)
    (apart : ∀ i y, Injective (c i y))
    (many : ∀ i, budget I U * (4+2*S.card) ≤ Fintype.card (X i))
    (rare : ∀ u, small (budget I U)
      (fun z : X (a u) × X (b u) => ¬ works u (c (a u) z.1) (c (b u) z.2))) :
    ∃ f : ∀ i, X i,
      Injective (fun z : I × Bool => c z.1 (f z.1) z.2) ∧
      (∀ i b, c i (f i) b ∉ S) ∧
      ∀ u, works u (c (a u) (f (a u))) (c (b u) (f (b u))) := by
  let A : Diff I ⊕ U → I := Sum.elim (fun t => t.val.1) a
  let B : Diff I ⊕ U → I := Sum.elim (fun t => t.val.2) b
  let bad : ∀ j, X (A j) × X (B j) → Prop
    | .inl t => collision c t.val.1 t.val.2
    | .inr u => fun z => ¬ works u (c (a u) z.1) (c (b u) z.2)
  have hne : ∀ j, A j ≠ B j := by
    rintro (t|u)
    · exact t.property
    · exact ne u
  have hp : ∀ i, small (budget I U) (hits c S i) := by
    intro i
    exact (Nat.mul_le_mul_left _ ((hits_card c key S i).trans (Nat.le_add_left _ _))).trans (many i)
  have hq : ∀ j, small (budget I U) (bad j) := by
    rintro (t|u)
    · change small (budget I U) (collision c t.val.1 t.val.2)
      unfold small
      rw [Fintype.card_prod]
      apply (Nat.mul_le_mul_left _ (collision_card c key _ _)).trans
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (many _))
    exact rare u
  obtain ⟨f,hf,hg⟩ := simultaneous (hits c S) A B hne bad hp hq
  refine ⟨f,?_,fun i d h => hf i ⟨d,h⟩,fun u => not_not.mp (hg (.inr u))⟩
  rintro ⟨i,d⟩ ⟨j,e⟩ h
  by_cases hn : i=j
  · subst j
    exact Prod.ext rfl (apart i (f i) h)
  exact False.elim (hg (.inl ⟨(i,j),hn⟩) ⟨d,e,h⟩)

end Turaudit.Sample
