module

public import Audit.CubicTuples
public import Audit.DenseProduct

/-! An explicit density bound for a complete three-partite box. Large lists also give a simultaneous injective assignment with a reserved set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W U : Type*} {S : Finset W} {T : Finset (Tri W)} {c r : ℕ}

def boxSize (c r : ℕ) := 4*c*r+4*cost c r*r+cost (cost c r) r*r

theorem box (hc : 0<c) (hr : 0<r) (ht : T ⊆ full S)
    (hh : S.card^3 ≤ c*T.card) (hs : boxSize c r ≤ S.card) :
    ∃ X Y Z : Finset W, r ≤ X.card ∧ r ≤ Y.card ∧ r ≤ Z.card ∧ X ×ˢ Y ×ˢ Z ⊆ T := by
  unfold boxSize at hs
  obtain ⟨X,P,_,hp,hx,hP,hu⟩ := rectangle (A:=S) (B:=S ×ˢ S) hc hr (by omega) ht
    (by rw [card_product,show S.card*(S.card*S.card)=S.card^3 by ring];exact hh)
  rw [card_product] at hP
  obtain ⟨Y,Z,_,_,hy,hz,hv⟩ := rectangle (cost_pos r hc) hr (by omega) hp hP
  have h₁ := cost_pos r (cost_pos r hc)
  refine ⟨X,Y,Z,hx.ge,hy.ge,Nat.le_of_mul_le_mul_left (by omega) h₁,?_⟩
  intro t ht'
  exact hu (mem_product.mpr ⟨(mem_product.mp ht').1,hv (mem_product.mp ht').2⟩)

theorem fresh_lists [Fintype U] [Nonempty W] (R : Finset W) (L : U → Finset W)
    (hl : ∀ i, R.card+Fintype.card U < (L i).card) :
    ∃ f : U → W, Function.Injective f ∧ ∀ i, f i ∈ L i ∧ f i ∉ R := by
  let K := R.card+Fintype.card U
  have h : ∀ i ∈ (univ : Finset U), ∀ B : Finset W, B.card ≤ K →
      ∃ x, x ∈ L i ∧ ({x}:Finset W).card ≤ 1 ∧ Disjoint ({x}:Finset W) B := by
    intro i _ B hb
    have ht : ¬ L i ⊆ B := fun hs => (hl i).not_ge ((card_le_card hs).trans hb)
    obtain ⟨x,hx,ho⟩ := not_subset.mp ht
    exact ⟨x,hx,by simp,by simpa⟩
  obtain ⟨f,hf,hi⟩ := Fresh.choose_disjoint univ R (fun i x => x ∈ L i)
    (fun _ x => {x}) 1 K (by simp [K]) h
  refine ⟨f,?_,fun i => ⟨(hf i (mem_univ _)).1,by simpa using (hf i (mem_univ _)).2.2⟩⟩
  intro i j he
  by_contra hn
  have hd := hi i (mem_univ _) j (mem_univ _) hn
  simp [he] at hd

end Turaudit.Cubic
