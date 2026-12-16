module

public import Audit.DRCFork

/-! The pair sampling rule in §11.4. The line pool is allowed to depend on the sampled right pair. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairs
open Finset SimpleGraph Cubic Glue
open scoped Classical
variable {W U V P L : Type*} [Fintype U] [Fintype V] [Fintype P] [Fintype L]
    {I : P → L → Prop} {M : Block U V} {G : SimpleGraph W}
    {d r p : ℕ} {T : Finset (Tri W)} {S : Finset W} {Q : Finset (W × W)}

def fee (B d r p x y : ℕ) := x^2*(y^3*(B*r+2*p)+x^3*(2*B*d)^3*r)

theorem fee_le {a b x y : ℕ} (h : a ≤ x) (k : b ≤ y) (B d r p : ℕ) :
    fee B d r p a b ≤ fee B d r p x y := by
  unfold fee
  gcongr

theorem rule (e : Edge I) (hf : (final (triple M) I).Free G)
    (hr : 2*avoidSize M I ≤ r) (ha : Atoms Q d) (ht : T ⊆ S ×ˢ Q)
    (hv : ∀ t ∈ T, Available M G (4*avoidSize M I) (vec t))
    (hh : ∀ q ∈ Q, ∃ A : Finset W, A.card ≤ p ∧ ∀ x, (x,q) ∈ T → r ≤ (onPool G A x).card) :
    T.card^3*r ≤ fee (avoidSize M I) d r p S.card Q.card := by
  let R := fun x q => (x,q) ∈ T
  have he : T.card ≤ count S Q R := count_set fun t h =>
    ⟨(mem_product.mp (ht h)).1,(mem_product.mp (ht h)).2,h⟩
  have hb := piece_size (triple M) e
  have h₁ := common_fee (M:=M) (G:=G) (R:=R) (S:=S)
    (b:=avoidSize M I) (K:=4*avoidSize M I) ha
    (by unfold avoidSize;omega) (fun x _ q _ h => hv _ h)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _))
  apply sample_bound h₁
  intro q hq Z _ hf' ht'
  obtain ⟨A,hA,hx⟩ := hh q hq
  exact pool_bound hf hr (fun x hz => hx x (hf' x hz)) hA ht'

theorem rectangle_atoms (D : Finset W) (h : D.card ≤ d)
    (hQ : ∀ q ∈ Q, q.1 ∈ D) (hh : ∀ x, (Q.filter fun q => q.1=x).card ≤ d) :
    Atoms Q d := by
  refine ⟨hh,?_⟩
  intro z
  apply le_trans _ h
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => hQ _ (mem_filter.mp h).1
  · exact fun _ hu _ hv he => Prod.ext he ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

end Turaudit.Pairs
