module

public import Audit.Available

/-! Simultaneous extension with protected vertices, including requested
external exclusions. Input availabilities are for individual triples. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph Finset
open scoped Classical
variable {P L U V E W : Type*}
  {B : Block U V} {J : P → L → Prop} {a : E → Fin 3 → P}
  {G : SimpleGraph W} {K : ℕ}

def joined (f : P ⊕ L → W) (g : E → Rest B → W) : Bundle P L E B → W :=
  Sum.elim f (Function.uncurry g) ∘ index B

theorem restrict_put {f : P ⊕ L → W} {g : E → Rest B → W}
    {e : E} {phi : (Inc.graph B.inc).Copy G}
    (ht : ∀ i, phi (.inl (B.tag i)) = f (.inl (a e i)))
    (hf : ∀ z, phi (label B z) = g e z) (u : U) :
    joined f g (.inl (put B a e u)) = phi (.inl u) := by
  by_cases h : ∃ i, B.tag i=u
  · obtain ⟨i,rfl⟩ := h
    rw [put_tag,ht]
    rfl
  · rw [show put B a e u = .inr (e,⟨u,h⟩) from put_inside B a e ⟨u,h⟩]
    exact (hf (.inl ⟨u,h⟩)).symm

theorem joined_inc {f : P ⊕ L → W} {g : E → Rest B → W}
    (old : ∀ x j, J x j → G.Adj (f (.inl x)) (f (.inr j)))
    (local' : ∀ e, Pattern B G (fun i => f (.inl (a e i))) (g e))
    {x j} (h : inc B J a x j) :
    G.Adj (joined f g (.inl x)) (joined f g (.inr j)) := by
  rcases j with l|⟨e,v⟩
  · rcases x with x|z
    · exact old x l h
    · exact False.elim h
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨phi,ht,hf⟩ := local' e
  rw [restrict_put ht hf]
  change G.Adj (phi (.inl u)) (g e (.inr v))
  rw [← hf]
  exact phi.toHom.map_adj (show (Inc.graph B.inc).Adj (.inl u) (.inr v) from hu)

theorem placement [Fintype P] [Fintype L] [Fintype E] [Fintype U] [Fintype V] [Nonempty W]
    (f : P ⊕ L → W) (hf : Function.Injective f)
    (old : ∀ x j, J x j → G.Adj (f (.inl x)) (f (.inr j)))
    (h : ∀ e, Available B G K (fun i => f (.inl (a e i))))
    (S : Finset W) (budget : S.card+Fintype.card (Bundle P L E B) ≤ K) :
    ∃ g : (graph B J a).Copy G,
      (∀ x, g (.inl (.inl x))=f (.inl x)) ∧ (∀ j, g (.inr (.inl j))=f (.inr j)) ∧
      ∀ z, g z ∈ S → ∃ u, (index B z)=.inl u := by
  let R := S ∪ univ.image f
  have hR : R.card ≤ S.card+Fintype.card (P ⊕ L) :=
    (card_union_le _ _).trans (Nat.add_le_add_left
      (card_image_le.trans (by rw [card_univ])) _)
  rw [parts_card,← add_assoc] at budget
  obtain ⟨g,hg,hi,hn⟩ := Sample.place K R _
    ((Nat.add_le_add_right hR _).trans budget) (fun e => (h e).valid)
  have apart : ∀ x z, f x ≠ Function.uncurry g z := by
    rintro x ⟨e,z⟩ eq
    exact hn e z (mem_union_right _ (mem_image.mpr ⟨x,mem_univ _,eq⟩))
  have hinj : Function.Injective (joined f g) :=
    (Wire.sum_inj hf hi apart).comp (parts B).injective
  let phi : (graph B J a).Copy G :=
    { toHom := ⟨joined f g,by
        rintro (x|j) (y|l) e
        · exact False.elim e
        · exact joined_inc old hg e
        · exact (joined_inc old hg e).symm
        · exact False.elim e⟩
      injective' := hinj }
  refine ⟨phi,fun _ => rfl,fun _ => rfl,?_⟩
  intro z hz
  change joined f g z ∈ S at hz
  rw [joined,Function.comp_apply] at hz
  cases he : index B z with
  | inl w => exact ⟨w,rfl⟩
  | inr w =>
    rw [he] at hz
    exact False.elim (hn w.1 w.2 (mem_union_left _ hz))

end Turaudit.Glue
