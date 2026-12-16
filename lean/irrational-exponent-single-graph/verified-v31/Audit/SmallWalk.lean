module

public import Audit.SmallRare

/-! A finite aggregate label obstruction for any family of legal paired steps. The statement includes lists with parallel copies. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Small
open Finset SimpleGraph Pairing Filter PowScale Real Topology
open scoped Classical
variable {W E : Type*} {S T : Finset E} {p : E → Twin W} {q Q n m : ℕ}
    {A : Option Bool → W} {v : W} {b : Bool} {s : W × W} {ρ : ℝ}
variable [Fintype W] {L : Finset (Single W)}

def Shut (L : Finset (Single W)) (m : ℕ) : Prop :=
  ∃ A : Option Bool → W, ∀ v, (∀ e ∈ Low.pool v A L, separated e) ∧
    ¬ Darts.Loop table (Low.pool v A L) (2*(m+1))

omit [Fintype W] in
theorem Shut.sub {L' : Finset (Single W)} (h : Shut L m) (hs : L' ⊆ L) :
    Shut L' m := by
  obtain ⟨A,ha⟩ := h
  refine ⟨A,fun v => ?_⟩
  have hi : Low.pool v A L' ⊆ Low.pool v A L := by
    apply image_mono
    apply filter_subset_filter
    exact filter_subset_filter _ (product_subset_product hs hs)
  exact ⟨fun _ he => (ha v).1 _ (hi he),fun hl => (ha v).2 (loop_mono _ hi hl)⟩

theorem small_vertices (T : Finset E) (p : E → Twin W) :
    Fintype.card (Darts.Vert (network p) T) ≤ 2*Fintype.card W^2 := by
  rw [Darts.support_size,two_mul]
  apply Nat.add_le_add
  · apply (card_le_univ _).trans
    simp [sq]
  · apply (card_le_univ _).trans
    simp [sq]

theorem obstruction (h : Shut L m) (hl : Legal L S p) (ht : Tests S p q)
    (hr : 0<ρ) (hw : Ready m ρ ((Fintype.card W:ℝ)^2)) :
    ρ*S.card ≤ 10*q := by
  by_contra! hb
  obtain ⟨A,ha⟩ := h
  let _ : Nonempty W := ⟨A none⟩
  obtain ⟨T,hs,hn,hf⟩ := select ht hr hb
  obtain ⟨he,hu⟩ := ha (A none)
  apply hu
  apply project hl A _ hs
  have hh := valid hl A _ he hs
  apply Darts.loop _ _ hh (rare hs hf) hn (by norm_num) hr.le
  exact hw _ (by exact_mod_cast small_vertices T p)

end Turaudit.Small
