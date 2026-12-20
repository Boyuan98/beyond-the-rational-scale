module

public import Audit.BaseDistribution
public import Audit.DRCRule

/-! Use the pair sampling rule with the square of the support. Only the first sampled point needs to be popular. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Subcritical
open Finset SimpleGraph Rect Cubic CycleGroup Pairing Filter PowScale
open scoped Classical
variable {Ω W : Type*} [Fintype Ω] {n K R U p : ℕ} {hn : R0.Legal n}
    {G : SimpleGraph W} {x y : Ω → W} {A X : Finset W}
variable {P Y : Type*} [Fintype P] [Fintype Y] {I : P → Y → Prop}

def candidate (hn : R0.Legal n) (G : SimpleGraph W) (K U : ℕ) (A X : Finset W) :=
  (X ×ˢ X ×ˢ X).filter (fun t => U ≤ (Pairs.onPool G A t.1).card ∧
    Glue.Available (Glue.small hn) G K (vec t))

theorem atoms (h : X.card ≤ R) : Pairs.Atoms (X ×ˢ X) R := by
  apply Pairs.rectangle_atoms X h (fun _ he => (mem_product.mp he).1)
  intro w
  apply le_trans _ h
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ he => (mem_product.mp (mem_filter.mp he).1).2
  · exact fun _ he _ hf hu => Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hu

theorem candidates (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hu : 2*Glue.avoidSize (Glue.small hn) I ≤ U) (ha : A.card ≤ p) (hx : X.card ≤ R) :
    let b := Glue.avoidSize (Glue.small hn) I
    (candidate hn G (4*b) U A X).card^3*U ≤ Pairs.fee b R U p R (R^2) := by
  intro b
  have hq : (X ×ˢ X).card ≤ R^2 := by rw [card_product,sq];exact Nat.mul_le_mul hx hx
  apply le_trans _ (Pairs.fee_le hx hq _ _ _ _)
  exact Pairs.rule e hf hu (atoms hx) (filter_subset _ _)
    (fun _ ht => (mem_filter.mp ht).2.2)
    (fun _ _ => ⟨A,ha,fun _ ht => (mem_filter.mp ht).2.1⟩)

def uncommon (G : SimpleGraph W) (x : Ω → W) (U : ℕ) (A : Finset W) :=
  univ.filter fun a => (Pairs.onPool G A (x a)).card < U

theorem few_uncommon (h : Glue.Incidences G x y R) (ha : univ.image y ⊆ A)
    (hs : (univ.image x).card ≤ R) :
    (uncommon G x U A).card ≤ R*U := by
  apply le_trans _ (Nat.mul_le_mul_right U hs)
  apply FinCount.upper (f:=x) (fun a _ => mem_image_of_mem _ (mem_univ a))
  intro w _
  by_cases hh : (Pairs.onPool G A w).card < U
  · apply le_trans _ hh.le
    apply card_le_card_of_injOn y
    · intro a he
      rw [← (FinCount.mem.mp he).2]
      exact mem_filter.mpr ⟨ha (mem_image_of_mem _ (mem_univ a)),h.adj a⟩
    · exact fun _ he _ hf ht =>
        h.inj (Prod.ext ((FinCount.mem.mp he).2.trans (FinCount.mem.mp hf).2.symm) ht)
  · suffices (FinCount.slice (uncommon G x U A) x w) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro a he
    rw [← (FinCount.mem.mp he).2] at hh
    exact hh (mem_filter.mp (FinCount.mem.mp he).1).2

end Turaudit.Subcritical
