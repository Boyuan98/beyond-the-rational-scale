import KWZ.FurediGraph

/-! # The finite lower bound from nonzero squares -/
namespace KWZ.Two
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] {m : ℕ}

theorem free [NeZero m] (h₂ : (2:F) ≠ 0) : (Family.H m).Free (graph F) := by
  rintro ⟨φ⟩
  let b : Family.Block m := .inr ()
  let p : Family.Vertex m := .inr (false,b,false)
  let q : Family.Vertex m := .inr (false,b,true)
  let u := fun x : Family.Point m => φ (.inl x)
  have hi : Function.Injective u := fun x y h =>
    Sum.inl.inj (φ.injective (show φ (.inl x) = φ (.inl y) from h))
  obtain ⟨h₁,h₂',h₃⟩ := Family.block_ne false b
  have hpq : φ p ≠ φ q := φ.injective.ne (by simp [p,q])
  refine no_three h₂ hpq (hi.ne h₁) (hi.ne h₂') (hi.ne h₃)
    (φ.toHom.map_adj ?_).1 (φ.toHom.map_adj ?_).1 (φ.toHom.map_adj ?_).1
    (φ.toHom.map_adj ?_).1 (φ.toHom.map_adj ?_).1 (φ.toHom.map_adj ?_).1
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

def toNeighbor (u : Pair F) (s : {a : F // a ≠ 0}) : Pair F :=
  (s.val-u.1, ⟨s.val^2/u.2.val, div_ne_zero (pow_ne_zero _ s.property) u.2.property.1,
    ⟨s.val / root u.2,by rw [div_pow,root_sq]⟩⟩)

lemma neighbor_inj (u : Pair F) : Function.Injective (toNeighbor u) := by
  intro s t h
  exact Subtype.ext (sub_left_inj.mp (congrArg Prod.fst h : s.val-u.1=t.val-u.1))

lemma neighbor_rel (u : Pair F) (s : {a : F // a ≠ 0}) : Related u (toNeighbor u s) := by
  change u.2.val*(s.val^2/u.2.val)=(u.1+(s.val-u.1))^2
  rw [mul_div_cancel₀ _ u.2.property.1,add_sub_cancel]

variable [Fintype F]

lemma degree_lower (u : Pair F) : Fintype.card F - 2 ≤ (graph F).degree u := by
  let S := univ.image (toNeighbor u)
  have hh : #S = Fintype.card F - 1 := by
    rw [show S = _ from rfl,card_image_of_injective _ (neighbor_inj u),card_univ]
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun a : F => a = 0)
  have hu : S ⊆ insert u ((graph F).neighborFinset u) := by
    intro v hv
    rcases mem_image.mp hv with ⟨s,_,rfl⟩
    by_cases he : u = toNeighbor u s
    · exact mem_insert.mpr (.inl he.symm)
    exact mem_insert.mpr (.inr ((mem_neighborFinset _ _ _).mpr ⟨neighbor_rel u s,he⟩))
  have hp := (card_le_card hu).trans (card_insert_le _ _)
  rw [card_neighborFinset_eq_degree] at hp
  omega

theorem finite_lower [NeZero m] (h₂ : (2:F) ≠ 0) :
    ∃ N, 2*N = Fintype.card F * (Fintype.card F - 1) ∧
      N * (Fintype.card F - 2) ≤ 2 * Family.ex m N := by
  refine ⟨Fintype.card (Pair F),?_,?_⟩
  · rw [Fintype.card_prod,← card_square h₂]
    ring
  · have hu := card_edgeFinset_le_extremalNumber (free (m := m) h₂)
    have h := sum_le_sum (s := (univ : Finset (Pair F)))
      (fun u _ => degree_lower u)
    rw [sum_const,card_univ,smul_eq_mul,sum_degrees_eq_twice_card_edges] at h
    exact h.trans (Nat.mul_le_mul_left _ hu)

end
end KWZ.Two
