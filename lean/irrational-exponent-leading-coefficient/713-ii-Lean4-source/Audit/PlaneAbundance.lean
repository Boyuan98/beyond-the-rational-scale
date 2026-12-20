module

public import Audit.PlaneCatalogue

/-! A factor of two of slack in the geometric count is sufficient. The count is the only hypothesis here on the point set. The cutoff on the characteristic is uniform in the Pell index and the ground field. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Catalog Vectors Matrix SimpleGraph
open scoped Classical
variable {k j q p₀ p : ℕ} {Y : Condition k}

def Abundant (Y : Condition k) (p₀ : ℕ) : Prop :=
  ∀ (T : Tower k) (p : ℕ), p.Prime → p₀<p → CharP T.a.L p →
    ∃ S : Finset (T.K × T.K), Fintype.card T.a.L ^ (2*k-117) ≤ 2*S.card ∧
      ∀ P⊆S, Y T P

theorem room (hk : 119≤k) (hj : 0<j) (hq : 2≤q) :
    2*size k j q ≤ (q^period k j)^(2*k-117) := by
  have hd := (approx_bounds (k:=k) (by omega) hj).1
  have h := width_pos hk hj
  unfold width at h
  rw [size,width,←pow_mul]
  calc
    _ ≤ q^d j * q^(period k j * (2*k-117)-d j) :=
      Nat.mul_le_mul_right _ (hq.trans (Nat.le_self_pow hd.ne' q))
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le (by omega)]

theorem Abundant.take (h : Abundant Y p₀) (T : Tower k) (hp : p.Prime)
    (hb : p₀<p) (hc : CharP T.a.L p) (hk : 119≤k) (hj : 0<j) (hq : 2≤q)
    (hl : Fintype.card T.a.L=q^period k j) (hs : T.a.t.S.card=q^(period k j-d j)-1) :
    Affine.Realises (models (classOf Y)) k j q := by
  obtain ⟨S,hw,hy⟩ := h T p hp hb hc
  rw [hl] at hw
  have := (room hk hj hq).trans hw
  obtain ⟨P,hP,he⟩ := Finset.exists_subset_card_eq (show size k j q ≤ S.card by omega)
  exact T.realises P (hy P hP) hl hs he

end Turaudit.PlaneModel
