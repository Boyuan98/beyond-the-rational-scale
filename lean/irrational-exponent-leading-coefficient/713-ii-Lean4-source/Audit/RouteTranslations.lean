module

public import Audit.RouteDomain

/-! Two translations into one dilation domain. Pointwise inequality comes from the disjointness of the two matchings; the endpoints avoiding the start reservoir is a separate property. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Routing
open Selector Finset Transport Matching Boards Real Filter
open scoped Classical
variable {V : Type*} {A Z S : Finset V} {E F Y : Finset (V × V)} {N θ : ℝ}
    {C : Comp V} {i : Bool} {D : Finset (Finset (V × V))} {U : Bool → V → V} {T : V → V}
    {x y z : V}

structure Maps (C : Comp V) (S : Finset V) (U : Bool → V → V) (T : V → V) : Prop where
  shift : ∀ i, ∀ x∈S, ∀ y∈S, C false x (U i x) y (U i y)
  ratio : ∀ i j, ∀ x∈S, ∀ y∈S, C true (U i x) (T (U i x)) (U j y) (T (U j y))
  inj : ∀ i, Set.InjOn (U i) S
  comp : ∀ i, Set.InjOn (T ∘ U i) S
  fresh : ∀ i, ∀ x∈S, U i x ∉ S
  ne : ∀ x∈S, U false x ≠ U true x

def translations (Y F : Finset (V × V)) (i : Bool) := lookup (if i then F else Y)

theorem mappings (hd : Dilation C A Z T) (h : Pack C false N θ (Z ×ˢ A) D)
    (hy : Y∈D) (hf : F∈D) (he : Y≠F) :
    Maps C (dom Y ∩ dom F) (translations Y F) T := by
  let S := dom Y ∩ dom F
  let P := fun i : Bool => if i then F else Y
  have hm (i) : P i∈D := by cases i; exact hy; exact hf
  have hs (i) : S ⊆ dom (P i) := by
    cases i
    · exact inter_subset_left
    · exact inter_subset_right
  have hv (i) (x) (hx : x∈S) : x∈Z ∧ translations Y F i x ∈ A :=
    mem_product.mp (h.sub _ (hm i) (reads (hs i hx)))
  have hu (i) : Set.InjOn (translations Y F i) S :=
    fun _ hx _ hy he => inj (h.matching _ (hm i)) (hs i hx) (hs i hy) he
  refine ⟨fun i _ hx _ hy => read_pair (h.compare _ (hm i)) (hs i hx) (hs i hy),
    fun i j x hx y hy => hd.agree _ (hv i x hx).2 _ (hv j y hy).2,hu,?_,?_,?_⟩
  · intro i x hx y hy hh
    exact hu i hx hy (hd.inj (hv i x hx).2 (hv i y hy).2 hh)
  · intro i x hx hs
    exact disjoint_left.mp hd.free (hv i x hx).2 (hv i _ hs).1
  · intro x hx ht
    have h₁ : (x,translations Y F false x)∈Y := reads (mem_inter.mp hx).1
    have h₂ : (x,translations Y F true x)∈F := reads (mem_inter.mp hx).2
    rw [ht] at h₁
    exact disjoint_left.mp (h.apart Y hy F hf he) h₁ h₂

end Turaudit.Routing
