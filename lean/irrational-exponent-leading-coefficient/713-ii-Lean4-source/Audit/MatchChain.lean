module

public import Audit.MatchLeg

/-! Check the eight ordered uses of a four-link comparator and all sixteen colours, including comparisons of a pair with itself. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Matching
open Finset Pairing Transport
open scoped Classical
variable {V W : Type*} {K : ℕ} {U : V × V → Finset (Spell W)} {E : Finset (V × V)}
    {x y z a b : V × V} {S : Finset W} {w u v t : Spell W} {H L R : ℝ}

def ink (u v w t : Spell W) (j : Wire.Colours) := (![u,v,w,t] : Fin 4 → Spell W) j.1 j.2

theorem neq_col (h : Disjoint (cols w) (cols t)) (j k : Fin 4) : w j ≠ t k := by
  intro he
  exact disjoint_left.mp h (col_iff.mpr ⟨j,he⟩) (col_iff.mpr ⟨k,rfl⟩)

theorem ink_inj (hu : Function.Injective u) (hv : Function.Injective v)
    (hw : Function.Injective w) (ht : Function.Injective t)
    (huv : Disjoint (cols u) (cols v)) (hwt : Disjoint (cols w) (cols t))
    (hc : Disjoint (cols u ∪ cols v) (cols w ∪ cols t)) : Function.Injective (ink u v w t) := by
  obtain ⟨ha,hb⟩ := disjoint_union_left.mp hc
  obtain ⟨huw,hut⟩ := disjoint_union_right.mp ha
  obtain ⟨hvw,hvt⟩ := disjoint_union_right.mp hb
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  fin_cases i <;> fin_cases k
  · exact Prod.ext rfl (hu h)
  · exact False.elim (neq_col huv j l h)
  · exact False.elim (neq_col huw j l h)
  · exact False.elim (neq_col hut j l h)
  · exact False.elim (neq_col huv.symm j l h)
  · exact Prod.ext rfl (hv h)
  · exact False.elim (neq_col hvw j l h)
  · exact False.elim (neq_col hvt j l h)
  · exact False.elim (neq_col huw.symm j l h)
  · exact False.elim (neq_col hvw.symm j l h)
  · exact Prod.ext rfl (hw h)
  · exact False.elim (neq_col hwt j l h)
  · exact False.elim (neq_col hut.symm j l h)
  · exact False.elim (neq_col hvt.symm j l h)
  · exact False.elim (neq_col hwt.symm j l h)
  · exact Prod.ext rfl (ht h)

def two (x : V × V) (i : Bool) := if i then x.2 else x.1

structure Realizes (U : V × V → Finset (Spell W)) (B : Wire.Alphabet V W) (i : Bool) : Prop where
  use : ∀ p w, w ∈ U p → B.usable i (B.val p.1) (B.val p.2) w
  rainbow : ∀ p w, w ∈ U p → Function.Injective w

theorem Join.compare {B : Wire.Alphabet V W} {i : Bool} (h : Join U K x y)
    (hB : Realizes U B i) : Wire.comparable B K i x.1 x.2 y.1 y.2 := by
  obtain ⟨z,hx,hy⟩ := h
  intro S hs
  obtain ⟨a,b,u,v,w,t,hu,hv,hw,ht,hu',hv',hw',ht',huv,hwt,hc⟩ := hx.together hy hs
  obtain ⟨h₁,h₂⟩ := common_iff.mp hu
  obtain ⟨h₄,h₃⟩ := common_iff.mp hv
  obtain ⟨h₅,h₆⟩ := common_iff.mp hw
  obtain ⟨h₈,h₇⟩ := common_iff.mp ht
  refine ⟨ink u v w t,⟨![two a,two z,two b],?_⟩,ink_inj (hB.rainbow _ _ h₁)
    (hB.rainbow _ _ h₃) (hB.rainbow _ _ h₅) (hB.rainbow _ _ h₇) huv hwt hc,?_⟩
  · intro j d
    fin_cases j <;> cases d
    · exact hB.use _ _ h₁
    · exact hB.use _ _ h₂
    · exact hB.use _ _ h₃
    · exact hB.use _ _ h₄
    · exact hB.use _ _ h₅
    · exact hB.use _ _ h₆
    · exact hB.use _ _ h₇
    · exact hB.use _ _ h₈
  · rintro ⟨j,d⟩ he
    fin_cases j
    · exact (fresh_iff.mpr hu') ⟨d,he⟩
    · exact (fresh_iff.mpr hv') ⟨d,he⟩
    · exact (fresh_iff.mpr hw') ⟨d,he⟩
    · exact (fresh_iff.mpr ht') ⟨d,he⟩

end Turaudit.Matching
