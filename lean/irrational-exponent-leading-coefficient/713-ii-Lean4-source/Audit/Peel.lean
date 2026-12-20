module

public import Audit.FiniteMoments
public import Mathlib.Data.Finset.Powerset

/-! §11.6, without specifying a deletion order. Maximise edge mass
minus nonnegative vertex fees on the incident supports. Fees may
depend on the vertex and on a larger, unpruned graph. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Peel
open Finset
open scoped Classical

variable {E X Y : Type*} (l : E → X) (r : E → Y) (w : E → ℝ)
    (p : X → ℝ) (q : Y → ℝ)

def fees (S : Finset E) := ∑ x ∈ S.image l, p x
def degree (S : Finset E) (x : X) := ∑ e ∈ S with l e = x, w e
def surplus (S : Finset E) := (∑ e ∈ S, w e) - fees l p S - fees r q S

theorem fees_mono {S T : Finset E} (hs : S ⊆ T) (hp : ∀ x, 0 ≤ p x) :
    fees l p S ≤ fees l p T :=
  sum_le_sum_of_subset_of_nonneg (image_mono l hs) (fun x _ _ => hp x)

theorem optimal {T : Finset E} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hmax : ∀ U ⊆ T, surplus l r w p q U ≤ surplus l r w p q T) {x : X}
    (hx : x ∈ T.image l) : p x ≤ degree l w T x := by
  let F := T.filter (fun e => l e = x)
  let U := T \ F
  have hu : U ⊆ T := sdiff_subset
  have hu' : U.image l ⊆ (T.image l).erase x := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨hu he,h⟩),
      mem_image_of_mem _ (hu he)⟩
  have h₁ : fees l p U + p x ≤ fees l p T := by
    unfold fees
    rw [← sum_erase_add _ _ hx]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg hu' (fun y _ _ => hp y)) _
  have h₂ := fees_mono r q hu hq
  have h₃ := hmax U hu
  have h₄ : (∑ e ∈ U, w e) + degree l w T x = ∑ e ∈ T, w e :=
    sum_sdiff (filter_subset _ _)
  unfold surplus at h₃
  linarith

theorem select (T : Finset E) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (rich : fees l p T + fees r q T < ∑ e ∈ T, w e) :
    ∃ S : Finset E, S ⊆ T ∧ S.Nonempty ∧
      (∑ e ∈ T, w e) - fees l p T - fees r q T ≤ ∑ e ∈ S, w e ∧
      (∀ x ∈ S.image l, p x ≤ degree l w S x) ∧
      (∀ y ∈ S.image r, q y ≤ degree r w S y) := by
  obtain ⟨S,hs,hbest⟩ := exists_max_image T.powerset (surplus l r w p q)
    ⟨T,mem_powerset.mpr (Subset.refl _)⟩
  have hst := mem_powerset.mp hs
  have hS := hbest T (mem_powerset.mpr (Subset.refl _))
  have h₁ : 0 ≤ fees l p S := sum_nonneg fun x _ => hp x
  have h₂ : 0 ≤ fees r q S := sum_nonneg fun y _ => hq y
  unfold surplus at hS
  have hm : ∀ U ⊆ S, surplus l r w p q U ≤ surplus l r w p q S :=
    fun _ hu => hbest _ (mem_powerset.mpr (Subset.trans hu hst))
  refine ⟨S,hst,?_,by linarith,fun _ hx => optimal l r w p q hp hq hm hx,?_⟩
  · by_contra! h
    have hw0 : (∑ e ∈ S, w e) = 0 := by simp [h]
    linarith
  · intro y hy
    apply optimal r l w q p hq hp _ hy
    intro U hu
    have h := hm U hu
    unfold surplus at *
    linarith

end Turaudit.Peel
