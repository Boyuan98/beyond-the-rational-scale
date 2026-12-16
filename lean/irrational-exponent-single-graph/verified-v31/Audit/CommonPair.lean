module

public import Audit.ExtendGlue

/-! A common ordered pair, allowed to depend on the excluded set,
lifts availability from R₀ to R₁ for an ordered triple. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph Finset
open scoped Classical
variable {U V W : Type*} {B : Block U V} {G : SimpleGraph W} {K : ℕ}
    {t : Fin 3 → W} {u : Bool → W}

theorem Available.inj (h : Available B G K t) : Function.Injective t := by
  obtain ⟨g,hg,_⟩ := h ∅ (by simp) (by simp)
  intro i j e
  rw [← hg,← hg] at e
  exact B.distinct (Sum.inl.inj (g.injective e))

def Common (B : Block U V) (G : SimpleGraph W) (K : ℕ) (t : Fin 3 → W) (u : Bool → W) :=
  ∀ i, Available B G K ![t i,u false,u true]

theorem Common.inject (h : Common B G K t u) (ht : Function.Injective t) :
    Function.Injective (Sum.elim t u) := by
  apply Wire.sum_inj ht
  · have ne : u false ≠ u true := (h 0).inj.ne (by decide : (1 : Fin 3) ≠ 2)
    rintro (_|_) (_|_) <;> simp [ne,Ne.symm ne]
  · intro i b
    cases b
    · exact (h i).inj.ne (by decide : (0:Fin 3)≠1)
    · exact (h i).inj.ne (by decide : (0:Fin 3)≠2)

abbrev vertices (_B : Block U V) := U ⊕ V

theorem common_pair [Fintype U] [Fintype V] {b : ℕ}
    (budget : b+Fintype.card (vertices (triple B)) ≤ K)
    (ht : Function.Injective t)
    (h : ∀ S : Finset W, S.card ≤ b → (∀ i, t i ∉ S) →
      ∃ u, (∀ a, u a ∉ S) ∧ Common B G K t u) :
    Available (triple B) G b t := by
  intro S hs hts
  obtain ⟨u,hu,hc⟩ := h S hs hts
  let f : Ends ⊕ Empty → W := Sum.elim (Sum.elim t u) Empty.elim
  have hi : Function.Injective f := Wire.sum_inj (hc.inject ht)
    (fun a => nomatch a) (fun _ a => nomatch a)
  have hv : ∀ e, Available B G K (fun i => f (.inl (arms e i))) := by
    intro e
    have he : (fun i => f (.inl (arms e i))) = ![t e,u false,u true] := by
      funext i; fin_cases i <;> rfl
    rw [he]
    exact hc e
  have : Nonempty W := ⟨t 0⟩
  obtain ⟨g,hg,_,hf⟩ := placement (J:=noLines) f hi (fun _ j => nomatch j) hv S
    ((Nat.add_le_add_right hs _).trans budget)
  refine ⟨g,fun i => hg (.inl i),?_⟩
  intro z ez
  obtain ⟨a,he⟩ := hf z ez
  rcases z with ((x|y)|(j|w))
  · change g (.inl (.inl x)) ∈ S at ez
    rw [hg] at ez
    rcases x with i|c
    · exact hts i ez
    · exact hu c ez
  · cases he
  · cases j
  · cases he

end Turaudit.Glue
