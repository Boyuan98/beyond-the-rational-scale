module

public import Audit.CompareTelescope

/-! Compress signed sums into Λ(2Λ²)^j w labels. Collisions have witnesses of size 2(3j+1) via one shared representative, even if the two inputs share no link record. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Compare
open Finset Catalog
open scoped Classical
variable {U Z I : Type} {f : Labels U Z} {b : Bool} {p q : U × U} {x y : U}
    {S : Finset (Atom U)} {n m k : ℕ} {w : World U} {P Q R : World U → Prop}
variable [Fintype U] [Fintype Z] {Λ : ℝ} {o : U} {B : Finset U} {j : ℕ}

def sumBound (U : Type) [Fintype U] (Λ : ℝ) (j : ℕ) := Λ*(2*Λ^2)^j*size U

theorem label_room (h : Scale f Λ) (j : ℕ) :
    size (Fin (j+1) → Z) ≤ sumBound U Λ j*(many U Λ)^j := by
  have hh : size (Fin (j+1) → Z)=(size Z)^(j+1) := by
    unfold size
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [hh]
  apply (pow_le_pow_left₀ (show 0≤size Z from Nat.cast_nonneg _) h.count (j+1)).trans_eq
  have hx : Λ*size U=(2*Λ^2)*many U Λ := by
    have h₁ := h.positive
    unfold many
    field_simp
  rw [pow_succ,show (Λ*size U)^j=((2*Λ^2)*many U Λ)^j from congrArg (·^j) hx,mul_pow]
  unfold sumBound
  ring

structure Sums (f : Labels U Z) (Λ : ℝ) (o : U) (B : Finset U) (j : ℕ) where
  label : SumInput B j → Keys (sumBound U Λ j)
  equality : ∀ u v, label u=label v → Cost f (2*(3*j+1)) (fun w => w.sum o u=w.sum o v)

theorem compress (h : Scale f Λ) (hb : Base f Λ o B) (j : ℕ) :
    Nonempty (Sums f Λ o B j) := by
  obtain ⟨c⟩ := cover (codes f o (j:=j)) (pow_pos h.many_pos j) (code_count h hb) (label_room h j)
  refine ⟨c.label,?_⟩
  intro u v he
  have h₁ := cost_common (c.overlap u)
  have h₂ := cost_common (c.overlap v)
  rw [c.identify u v he] at h₁
  rw [two_mul]
  exact (h₁.both h₂).map (fun _ h => h.1.trans h.2.symm)

end Turaudit.Compare
