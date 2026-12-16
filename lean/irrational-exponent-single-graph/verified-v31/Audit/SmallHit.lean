module

public import Audit.CycleFinish

/-! A label can be chosen separately at every incident state. The sum of the resulting largest fibres equals the count for a single state-dependent choice. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E U : Type*} {S T : Finset E} {x : E → U} {y : E → W} {q Q : ℕ}

def success (S : Finset E) (x : E → U) (y : E → W) (g : U → W) :=
  S.filter fun t => y t = g (x t)

def Limit (S : Finset E) (x : E → U) (y : E → W) (q : ℕ) : Prop :=
  ∀ g : U → W, (success S x y g).card ≤ q

def hit (S : Finset E) (x : E → U) (y : E → W) (u : U) (w : W) :=
  (S.filter fun t => x t=u ∧ y t=w).card

theorem Limit.sub (h : Limit S x y q) (hs : T ⊆ S) : Limit T x y q :=
  fun g => (card_le_card (filter_subset_filter _ hs)).trans (h g)

theorem Limit.relax (h : Limit S x y q) (hq : q≤Q) : Limit S x y Q :=
  fun g => (h g).trans hq

theorem hit_mono (hs : T ⊆ S) (x : E → U) (y : E → W) (u : U) (w : W) :
    hit T x y u w ≤ hit S x y u w := card_le_card (filter_subset_filter _ hs)

theorem hit_sum (S : Finset E) (x : E → U) (y : E → W) (g : U → W) :
    ∑ u ∈ S.image x, hit S x y u (g u) = (success S x y g).card := by
  have hh : ∀ e ∈ success S x y g, x e ∈ S.image x :=
    fun _ he => mem_image_of_mem _ (mem_filter.mp he).1
  rw [FinCount.split hh]
  apply sum_congr rfl
  intro u _
  apply congrArg Finset.card
  ext t
  simp only [mem_filter,FinCount.mem,success]
  exact ⟨fun h => ⟨⟨h.1,by rw [h.2.1,h.2.2]⟩,h.2.1⟩,
    fun h => ⟨h.1.1,h.2,by rw [← h.2]; exact h.1.2⟩⟩

variable [Fintype W]
def most (S : Finset E) (x : E → U) (y : E → W) (u : U) :=
  univ.sup (hit S x y u)

theorem hit_le (S : Finset E) (x : E → U) (y : E → W) (u : U) (w : W) :
    hit S x y u w ≤ most S x y u := le_sup (f:=hit S x y u) (mem_univ w)

theorem Limit.sum [Nonempty W] (h : Limit S x y q) :
    ∑ u ∈ S.image x, most S x y u ≤ q := by
  choose g _ hg using fun u => exists_max_image univ (hit S x y u) univ_nonempty
  refine le_trans ?_ ((hit_sum S x y g).trans_le (h g))
  exact sum_le_sum fun u _ => Finset.sup_le (hg u)

end Turaudit.Small
