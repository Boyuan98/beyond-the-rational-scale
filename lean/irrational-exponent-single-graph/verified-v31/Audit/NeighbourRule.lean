module

public import Audit.BadTriples

/-! The neighbour sampling rule in §11.4, including the numerical
constant 1/16. The incidence distribution need not be uniform on points. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open Finset SimpleGraph FinCount
open scoped Classical
variable {U V W P L Ω : Type*} [Fintype Ω] {B : Block U V} {G : SimpleGraph W}
    {K d b : ℕ} {x j : Ω → W}

structure Incidences (G : SimpleGraph W) (x j : Ω → W) (d : ℕ) : Prop where
  adj : ∀ a, G.Adj (x a) (j a)
  inj : Function.Injective (fun a => (x a,j a))
  atom : ∀ w, (univ.filter fun a => x a=w).card ≤ d
  line : ∀ w, (univ.filter fun a => j a=w).card ≤ d
  few : 2*(univ.image j).card ≤ Fintype.card Ω

theorem avoid_inc (h : Incidences G x j d) (small : 8*b*d < Fintype.card Ω)
    (keep : 4*(rejected B G K x).card < Fintype.card Ω)
    (S : Finset W) (hs : S.card ≤ b) :
    ∃ a c, a≠c ∧ j a=j c ∧ reliable B G K x (x a) ∧ reliable B G K x (x c) ∧
        x a ∉ S ∧ x c ∉ S ∧ j a ∉ S := by
  let E := rejected B G K x ∪ univ.filter (fun a => x a ∈ S) ∪ univ.filter (fun a => j a ∈ S)
  have hE : E.card ≤ (rejected B G K x).card + b*d + b*d :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left ((forbidden_card x S h.atom).trans
        (Nat.mul_le_mul_right _ hs)) _)) ((forbidden_card j S h.line).trans
        (Nat.mul_le_mul_right _ hs)))
  let R := (univ : Finset Ω) \ E
  have hR : (univ.image j).card < R.card := by
    have ht : Fintype.card Ω-E.card ≤ R.card := by
      simpa only [card_univ] using le_card_sdiff E (univ : Finset Ω)
    have := h.few
    rw [mul_assoc] at small
    omega
  have hnot : ¬Set.InjOn j R := by
    intro hi
    have hl := card_le_card (image_mono j (subset_univ R))
    rw [card_image_of_injOn hi] at hl
    exact hR.not_ge hl
  unfold Set.InjOn at hnot
  push Not at hnot
  obtain ⟨a,ha,c,hc,hj,hne⟩ := hnot
  have safe : ∀ u ∈ R, reliable B G K x (x u) ∧ x u ∉ S ∧ j u ∉ S := by
    intro u hu
    have h' := (mem_sdiff.mp hu).2
    refine ⟨Classical.byContradiction fun hn => h' (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hn⟩))),
      fun hx => h' (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx⟩))),
      fun hy => h' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩))⟩
  exact ⟨a,c,hne,hj,(safe _ ha).1,(safe _ hc).1,
    (safe _ ha).2.1,(safe _ hc).2.1,(safe _ ha).2.2⟩

theorem fresh_fork (h : Incidences G x j d) (small : 8*b*d < Fintype.card Ω)
    (keep : 4*(rejected B G K x).card < Fintype.card Ω) :
    Sample.valid b (fork G (reliable B G K x)) := by
  intro S hs
  obtain ⟨a,c,hne,hj,ha,hc,h₁,h₂,h₃⟩ := avoid_inc h small keep S hs
  have he : x a ≠ x c := fun he => hne (h.inj (Prod.ext he hj))
  have h₄ := h.adj a
  have h₅ : G.Adj (x c) (j a) := hj.symm ▸ h.adj c
  refine ⟨![x a,x c,j a],⟨ha,hc,h₄,h₅⟩,?_,?_⟩
  · intro p q e
    fin_cases p <;> fin_cases q <;> simp_all [h₄.ne.symm,h₅.ne.symm,he.symm]
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃

variable [Fintype U] [Fintype V] [Fintype P] [Fintype L] {I : P → L → Prop}

theorem neighbour_rule (e : Edge I) (h : Incidences G x j d)
    (hfree : (final (triple B) I).Free G) (small : 8*avoidSize B I*d < Fintype.card Ω) :
    Fintype.card Ω ^ 3 ≤ 16*(bad3 B G (4*avoidSize B I) x).card := by
  by_contra! hf
  have pos : 0 < Fintype.card Ω := (Nat.zero_le _).trans_lt small
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp pos
  have : Nonempty W := ⟨x a⟩
  apply hfree
  apply reserve_forks B I _ (fresh_fork h small (retain _ _ _ _ hf))
  intro t ht hg
  have hsize := piece_size (triple B) e
  exact sample x (K:=4*avoidSize B I) (by unfold avoidSize;omega) ht h.atom small hg

end Turaudit.Glue
