module

public import Audit.CubicTuples

/-! Sample from the whole common neighbourhood, with replacement. Every sufficiently large subset must still contain a high-codegree triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
variable {W U V : Type*} [Fintype W] {G : SimpleGraph W} {J : Reln W}
    {K q b : ℕ} {M : Glue.Block U V} {S : Finset W}

def deficient (M : Glue.Block U V) (G : SimpleGraph W) (K : ℕ) (J : Reln W) (q : ℕ)
    (S : Finset W) := (full S).filter fun p =>
      ¬Glue.Available M G K (vec p) ∨ (fibre J p).card < q

def val (S : Finset W) : ↥S → W := fun x => x.val

theorem bad_in : (Glue.bad3 M G K (val S)).card ≤ (deficient M G K J q S).card := by
  apply card_le_card_of_injOn (fun p => (p.1.val,p.2.1.val,p.2.2.val))
  · intro p hp
    exact mem_filter.mpr ⟨(in_full _).mpr ⟨p.1.property,p.2.1.property,p.2.2.property⟩,
      Or.inl (mem_filter.mp hp).2⟩
  · intro p _ p' _ he
    obtain ⟨h,h'⟩ := Prod.mk.inj he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h'
    exact Prod.ext (Subtype.ext h) (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

omit [Fintype W] in
theorem atom (S : Finset W) (w : W) : (univ.filter fun u => val S u=w).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  exact Subtype.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

theorem reliable_high (hS : 8*b < S.card)
    (hf : 16*(deficient M G K J q S).card < S.card^3) (R : Finset W) (hr : R.card ≤ b) :
    ∃ p, q ≤ (fibre J p).card ∧
      ∀ i, Glue.reliable M G K (val S) (vec p i) ∧ vec p i ∉ R := by
  have hb := (Nat.mul_le_mul_left 16 (bad_in (S:=S) (M:=M) (G:=G) (K:=K) (J:=J) (q:=q))).trans_lt hf
  rw [← Fintype.card_coe S] at hb
  have hx := Glue.retain M G K (val S) hb
  rw [Fintype.card_coe] at hx
  let E := R ∪ (Glue.rejected M G K (val S)).image (val S)
  let T := S \ E
  have he : E.card ≤ b+(Glue.rejected M G K (val S)).card :=
    (card_union_le _ _).trans (Nat.add_le_add hr card_image_le)
  have ht : S.card ≤ 2*T.card := by
    have : S.card-E.card ≤ T.card := le_card_sdiff E S
    omega
  have hh : ¬ full T ⊆ deficient M G K J q S := by
    intro h
    have hc := card_le_card h
    rw [full_card] at hc
    have hg := Nat.pow_le_pow_left ht 3
    rw [mul_pow] at hg
    norm_num at hg
    omega
  obtain ⟨p,hp,hn⟩ := not_subset.mp hh
  have hs : p ∈ full S := by
    obtain ⟨hx,hy,hz⟩ := (in_full _).mp hp
    exact (in_full _).mpr ⟨sdiff_subset hx,sdiff_subset hy,sdiff_subset hz⟩
  refine ⟨p,le_of_not_gt (fun he => hn (mem_filter.mpr ⟨hs,Or.inr he⟩)),?_⟩
  intro i
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (vec_in _ hp i)
  refine ⟨?_,fun hu => h₂ (mem_union_left _ hu)⟩
  by_contra hn'
  exact h₂ (mem_union_right _ (mem_image.mpr
    ⟨⟨vec p i,h₁⟩,mem_filter.mpr ⟨mem_univ _,hn'⟩,rfl⟩))

end Turaudit.Cubic
