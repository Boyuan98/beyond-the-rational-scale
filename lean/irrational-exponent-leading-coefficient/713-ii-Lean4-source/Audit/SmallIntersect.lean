module

public import Audit.SmallScreen

/-! The complete intersection list, with both small pair supports removed and the diagonal paid exactly by one step per triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable {L : Finset (Single W)} {U : Finset (Twin W)} {D B R H K F g : ℕ} {k : Bool}
variable {V : Finset (Twin W)} {e f : Twin W}
variable {C : Finset ((W × W) × W)} {P : Finset (W × W)} {Y : ℕ}
variable {Z : ℕ}

def paired (L : Finset (Single W)) (K : ℕ) := FinCount.twins (screen L K) across
def links (L : Finset (Single W)) (K : ℕ) := (paired L K).filter fun e => e.1.z≠e.2.z
def large (L : Finset (Single W)) (K Z : ℕ) := high (links L K) pole (Z^2)

theorem paired_lower (L : Finset (Single W)) (K : ℕ) :
    (screen L K).card^2 ≤ (locations L across).card*(paired L K).card :=
  FinCount.sharing fun _ he => appears _ (mem_screen.mp he).1

theorem read_pair (he : e ∈ paired L K) :
    e.1 ∈ L ∧ e.2 ∈ L ∧ e.1.r=e.2.r ∧ supported L K e.1 ∧ supported L K e.2 := by
  obtain ⟨⟨h₁,h₂⟩,hh⟩ := FinCount.twins_mem.mp he
  obtain ⟨h₁,h₁'⟩ := mem_screen.mp h₁
  obtain ⟨h₂,h₂'⟩ := mem_screen.mp h₂
  exact ⟨h₁,h₂,both (b:=false) (Prod.mk.inj hh).1 (Prod.mk.inj hh).2,h₁',h₂'⟩

theorem no_diag (sh : Shape L D) (K : ℕ) :
    (paired L K).card ≤ (links L K).card+L.card := by
  have hu : paired L K ⊆ links L K ∪ L.image (fun t => (t,t)) := by
    intro t ht
    obtain ⟨h₁,h₂,hr,_⟩ := read_pair ht
    by_cases he : t.1.z=t.2.z
    · exact mem_union_right _ (mem_image.mpr ⟨_,h₁,Prod.ext rfl (sh.unique _ h₁ _ h₂ he hr)⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,he⟩)
  exact (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

theorem all_links (L : Finset (Single W)) (K : ℕ) : Links L (links L K) :=
  ⟨fun _ he => (read_pair (mem_filter.mp he).1).1,
    fun _ he => (read_pair (mem_filter.mp he).1).2.1,
    fun _ he => (read_pair (mem_filter.mp he).1).2.2.1,fun _ he => (mem_filter.mp he).2⟩

theorem large_cost (h : (locations L Low.Step.z).card ≤ R) (K Z : ℕ) :
    (links L K).card ≤ (large L K Z).card+R^2*Z^2 := by
  have hs : poles (links L K) ⊆ locations L Low.Step.z ×ˢ locations L Low.Step.z := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := occurs.mp hs
    exact mem_product.mpr ⟨appears _ ((all_links L K).left _ he),
      appears _ ((all_links L K).right _ he)⟩
  have hh := card_le_card hs
  rw [card_product] at hh
  exact (high_loss _ _ _).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (hh.trans (by rw [sq]; exact Nat.mul_le_mul h h))) _)

theorem either [Fintype W] (sh : Shape L D)
    (hp : ∀ b, (locations L (row b)).card ≤ R)
    (hf : ∀ b, Few L (joint b) B) (ha : Few L across Y) (hw : Few L Low.Step.z F)
    (hk : 0<K) (hh : 0<H) (hg : Cap W m g) (hs : Closed L m)
    (hd : 2*(g+3)*D ≤ K) (hd' : 2*(g+3)*D ≤ H)
    (h₀ : 8*(g+3)*B^2 ≤ Z*K^2) :
    (large L K Z).card*H^2 ≤ 4*(g+3)*(L.card*F) ∨
    (large L K Z).card*K^2 ≤ 16*(g+3)*H*(R^2*((Y+D^2+B)*Y)) :=
  alternative ((all_links L K).sub (filter_subset _ _)) sh
    (fun _ he => (read_pair (mem_filter.mp (mem_filter.mp he).1).1).2.2.2)
    (high_many _ _ _) hp hf ha hw hk hh hg hs hd hd' h₀

end Turaudit.Small
