module

public import Audit.SelectField

/-! A field element is a ratio of two differences in a sufficiently
large set. The formula is stable under the four assigned images. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Select
open Finset
open scoped Classical
variable {R K : Type*} [Field R] [Field K] [Fintype R]

theorem difference_ratio (S : Finset R) (h : Fintype.card R < S.card^2) (y : R) :
    ∃ a b c d : S, c ≠ d ∧ y=(b.val-a.val)/(c.val-d.val) := by
  have hh : Fintype.card R < Fintype.card (S × S) := by
    rw [Fintype.card_prod,Fintype.card_coe,← sq]
    exact h
  obtain ⟨⟨a,c⟩,⟨b,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun z : S × S => z.1.val + y*z.2.val) hh
  change a.val+y*c.val=b.val+y*d.val at he
  have hcd : c ≠ d := by
    rintro rfl
    exact hne (Prod.ext (Subtype.ext (add_right_cancel he)) rfl)
  refine ⟨a,b,c,d,hcd,?_⟩
  rw [eq_div_iff (sub_ne_zero.mpr (Subtype.val_injective.ne hcd))]
  linear_combination he

theorem retrieve {S : Finset R} (h : Fintype.card R < S.card^2)
    (f : S → R) (hf : Function.Injective f) (y : R) :
    ∃ z : R, ∃ a b c d : S, c ≠ d ∧ f c ≠ f d ∧
      y=(b.val-a.val)/(c.val-d.val) ∧ z=(f b-f a)/(f c-f d) := by
  obtain ⟨a,b,c,d,hn,he⟩ := difference_ratio S h y
  exact ⟨_,a,b,c,d,hn,hf.ne hn,he,rfl⟩

theorem transfer4 (σ : K ≃+* K) (x f : Fin 4 → K)
    (h : ∀ i, σ (x i) = f i) :
    σ ((x 1 - x 0)/(x 2 - x 3)) = (f 1 - f 0)/(f 2 - f 3) := by
  simp only [map_div₀,map_sub,h]

theorem order_prime {k : ℕ} (hk : k.Prime) (σ : K ≃+* K) (h : σ^k=1)
    (hn : ∃ x : K, σ x ≠ x) : orderOf σ = k := by
  obtain ⟨x,hx⟩ := hn
  rcases (Nat.dvd_prime hk).mp (orderOf_dvd_of_pow_eq_one h) with he|he
  · rw [orderOf_eq_one_iff.mp he] at hx
    exact (hx rfl).elim
  exact he

end Turaudit.Select
