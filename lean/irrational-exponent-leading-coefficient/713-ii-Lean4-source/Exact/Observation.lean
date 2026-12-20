module

public import Exact.Drawing

/-! Both observed tables compute their advertised operations on the actual chart. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Matrix Vectors Boards PG Module
open scoped Classical


namespace Drawing
variable {W R : Type} [Field R] [Fintype W] {G : SimpleGraph W} {D : Drawing G R}
    {x y a b : W} {s : UnitScale} {q : ℕ} {T : Tables s G q}
    {H : PG.Axes R (Vec R)} {i : Bool} (d : D.Aligned T H)
include d

theorem Aligned.atA (h : x∈T.indices .A) : H.a (D.v x)=0 ∧ H.b (D.v x)≠0 :=
  ⟨(d.a _).mpr (D.hit (Tables.on_frame h)),fun he =>
    D.off T.base.1 (Tables.on_frame h) T.base.2.1
      (Tables.not_special h).1.symm (T.frame_inj.ne (by decide)) ((d.b _).mp he)⟩

theorem Aligned.atB (h : x∈T.indices .B) :
    H.b (D.v x)=0 ∧ H.a (D.v x)≠0 ∧ H.d (D.v x)≠0 := by
  obtain ⟨hA,hB,_,ho,hd,_⟩ := T.base
  have hx := Tables.on_frame h
  have hn := Tables.not_special h
  rw [d.d]
  exact ⟨(d.b _).mpr (D.hit hx),fun he =>
    D.off hB hx hA hn.1.symm (T.frame_inj.ne (by decide)) ((d.a _).mp he),
    D.off ho hx hd hn.2.symm (T.frame_inj.ne (by decide))⟩

theorem Aligned.nz (h : x∈T.indices .B) : PG.right H (D.v x)≠0 :=
  div_ne_zero (d.atB h).2.2 (d.atB h).2.1

theorem Aligned.distinct (h : x∈T.indices .B) (h' : y∈T.indices .B)
    (e : PG.right H (D.v x)=PG.right H (D.v y)) : x=y := by
  by_contra hn
  exact D.sep (Tables.on_frame h) (Tables.on_frame h') hn
    ⟨_,div_ne_zero (d.atB h).2.1 (d.atB h').2.1,PG.right_unique H (dim R) (d.atB h).1
      (d.atB h').1 (d.atB h).2.1 (d.atB h').2.1 e⟩

def tint (D : Drawing G R) (H : PG.Axes R (Vec R)) (i : Bool) (z : W) :=
  if i then PG.ratio H (D.v z) else PG.right H (D.v z)

theorem Aligned.observe (h : (T.book i).edge x a) :
    PG.right H (D.v x)=Selector.act i (D.tint H i ((T.book i).ink x a)) (PG.left H (D.v a)) ∧
    (i=true → D.tint H i ((T.book i).ink x a)≠0) := by
  let l := T.both.wit i x a
  let z := (T.book i).ink x a
  obtain ⟨ha,hx,hz⟩ := Tables.roles h
  have hl := Tables.cell h
  have hp := Tables.used_pool hl
  have h₁ : G.Adj a l := Tables.incident hl (.inl rfl)
  have h₂ : G.Adj x l := Tables.incident hl (.inr (.inl rfl))
  have h₃ : G.Adj z l := Tables.incident hl (.inr (.inr rfl))
  have h₄ := Tables.on_frame hz
  have hv : D.form l H.v ≠ 0 := by
    rw [d.v]
    exact D.off (Tables.on_frame ha) T.base.1 h₁ (Tables.not_special ha).1
      (Tables.frame_light hp .A).ne
  have h₅ : H.a (D.v z)≠0 := fun he =>
    D.off h₁ h₃ (Tables.on_frame ha) (Tables.separate ha hz (by cases i <;> decide))
      (Tables.frame_light hp .A).ne.symm ((d.a _).mp he)
  have he := PG.observer H (dim R) (D.form l) (d.atA ha).1 (d.atA ha).2
    (d.atB hx).1 (d.atB hx).2.1 hv (D.hit h₁) (D.hit h₂) _ (D.hit h₃)
  cases i
  · refine ⟨PG.addition H h₅ ?_ he,fun h => by contradiction⟩
    rw [←d.c]
    exact D.hit h₄
  refine ⟨PG.multiplication H h₅ ?_ he,?_⟩
  · rw [d.d];exact D.hit h₄
  intro _
  apply div_ne_zero _ h₅
  apply neg_ne_zero.mpr
  intro hn
  exact D.off h₂ h₃ (Tables.on_frame hx) (Tables.separate hx hz (by decide))
    (Tables.frame_light hp .B).ne.symm ((d.b _).mp hn)

end Drawing
end Turaudit.Exact
