module

public import Audit.WordDiscard

/-! For every fixed error denominator m, the fraction of blocked private choices is at most 1/m, uniformly in the table, surviving pair and word. The discarded set is independent of m. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire Filter Real
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}
variable {N b₀ : ℝ}

theorem Usable.error (hu : Usable T K N i x y w) (h : Room N K m)
    (hb : Bounds N b₀ T) :
    m*((rejected T i w K x y).card + 24*(T.indices .A).card) ≤ Fintype.card (Draw T x y) := by
  have hn := zero_lt_one.trans h.one
  have hc : (m:ℝ)*(((rejected T i w K x y).card:ℝ) + 24*(T.indices .A).card) ≤
      (Fintype.card (Draw T x y):ℝ) := by
    have hl : 0 ≤ Transport.low N := rpow_nonneg hn.le _
    apply le_trans _ (le_trans h.pair ?_)
    · exact mul_le_mul_of_nonneg_left (add_le_add hu.low
        (mul_le_mul_of_nonneg_left (hb.index _) (by norm_num))) (Nat.cast_nonneg _)
    · rw [sq]
      simp only [Draw,Fintype.card_prod,Nat.cast_mul]
      exact mul_le_mul (options_lower hb hu.ends.1) (options_lower hb hu.ends.2.1)
        hl (Nat.cast_nonneg _)
  exact_mod_cast hc

theorem Usable.small (hu : Usable T K N i x y w) (h : Room N K m) (hb : Bounds N b₀ T) :
    Sample.small m (fun o : Draw T x y =>
      Blocked T i w K (draw T x y (decode T i x y w) o)) := by
  obtain ⟨hr,hx,hy⟩ := sound hu.1
  exact reject_small hr hx hy (hu.error h hb)

theorem small_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : Sample.small m Q) (h₁ : ∀ o, P o → Q o) : Sample.small m P := by
  have hi : Function.Injective (fun o : {x // P x} => (⟨o.val,h₁ o.val o.property⟩ : {x // Q x})) :=
    fun _ _ he => Subtype.ext (congrArg (fun z : {x // Q x} => z.val) he)
  exact (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective _ hi)).trans h

open Selector

theorem Usable.replace {A X J P L : Type*} {n : ℕ} (D : Specs n A X) (t : Forest X J P L)
    (k : Stable n A X J → W) (u : Use n A X)
    (hu : Usable T K N i x y w) (h : Room N K m) (hb : Bounds N b₀ T)
    (hw : ∀ j, k (.colour (word u) j)=w j) :
    Sample.small m (fun o : T.options x × T.options y =>
      ¬Sample.valid K (Wire.ready D t T.physical k u (T.coords x o.1) (T.coords y o.2))) := by
  apply small_mono (hu.small h hb)
  intro o ho
  by_contra he
  exact ho (valid_of_unblocked D t k u he hw)

end Turaudit.Transport
