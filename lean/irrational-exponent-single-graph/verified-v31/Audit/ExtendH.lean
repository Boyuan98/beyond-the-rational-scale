module

public import Audit.PairSample

/-! The last step of cleaning: the small graph supplies the old
incidences and fresh pairs of neighbours. Extension is in the larger
graph, not necessarily in the pruned one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph Finset
open scoped Classical
variable {P L U V W Y : Type*} [Fintype P] [Fintype L] [Fintype U] [Fintype V]
  {B : Block U V} {G : SimpleGraph W} {I : P → L → Prop} {K : ℕ}

abbrev Count (B : Block U V) (I : P → L → Prop) :=
  Fintype.card (Bundle (Hub P L) L (Edge I) B)

theorem reserve_room (B : Block U V) (I : P → L → Prop) :
    Fintype.card (P ⊕ L) + Fintype.card L * Fintype.card Bool ≤ Count B I := by
  unfold Count
  rw [parts_card]
  simp only [Hub,Fintype.card_sum,Fintype.card_prod]
  omega

theorem two_new {S : Finset W} {m : ℕ} (h : m+2 ≤ S.card) :
    Sample.valid m (fun z : Bool → W => ∀ b, z b ∈ S) := by
  intro R hr
  have h₂ := le_card_sdiff R S
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < (S \ R).card from by omega)
  refine ⟨fun b => if b then v else u,?_,?_,?_⟩
  · rintro (_|_)
    · exact (mem_sdiff.mp hu).1
    · exact (mem_sdiff.mp hv).1
  · rintro (_|_) (_|_) <;> simp [ne,Ne.symm ne]
  · rintro (_|_)
    · exact (mem_sdiff.mp hu).2
    · exact (mem_sdiff.mp hv).2

theorem extend_H [Nonempty W] (g : (Inc.graph I).Copy G) (S : L → Finset W)
    (size : Count B I ≤ K)
    (many : ∀ j, Count B I + 2 ≤ (S j).card)
    (neigh : ∀ j, ∀ x ∈ S j, G.Adj x (g (.inr j)))
    (retained : ∀ x j, I x j → g (.inl x) ∈ S j)
    (good : ∀ j, ∀ t : Fin 3 → W, Function.Injective t → (∀ i, t i ∈ S j) →
      Available B G K t) : final B I ⊑ G := by
  let R := univ.image g
  have hs : R.card + Fintype.card L * Fintype.card Bool ≤ Count B I :=
    (Nat.add_le_add_right (card_image_le.trans (by rw [card_univ])) _).trans (reserve_room B I)
  obtain ⟨z,hz,hi,hr⟩ := Sample.place (Count B I) R _ hs (fun j => two_new (many j))
  let f : (Hub P L ⊕ L) → W
    | .inl (.inl x) => g (.inl x)
    | .inl (.inr (j,b)) => z j b
    | .inr j => g (.inr j)
  have sep : ∀ j b x, z j b ≠ g x :=
    fun j b x e => hr j b (mem_image.mpr ⟨x,mem_univ _,e.symm⟩)
  have core : Function.Injective g := g.injective
  have hf : Function.Injective f := by
    rintro ((x|⟨i,a⟩)|j) ((y|⟨k,b⟩)|l) he
    · exact congrArg Sum.inl (congrArg Sum.inl (Sum.inl.inj (core he)))
    · exact False.elim (sep k b (.inl x) he.symm)
    · exact False.elim (Sum.inl_ne_inr (core he))
    · exact False.elim (sep i a (.inl y) he)
    · exact congrArg Sum.inl (congrArg Sum.inr (hi he))
    · exact False.elim (sep i a (.inr l) he)
    · exact False.elim (Sum.inr_ne_inl (core he))
    · exact False.elim (sep k b (.inr j) he.symm)
    · exact congrArg Sum.inr (Sum.inr.inj (core he))
  have old : ∀ x j, spoke x j → G.Adj (f (.inl x)) (f (.inr j)) := by
    rintro (x|⟨j,b⟩) l hl
    · exact False.elim hl
    change j=l at hl
    subst l
    exact neigh j _ (hz j b)
  have av : ∀ e, Available B G K (fun i => f (.inl (pins I e i))) := by
    intro e
    apply good e.val.2
    · exact fun i j h => pins_inj I e (Sum.inl.inj (hf h))
    · intro i
      fin_cases i
      · exact retained _ _ e.property
      · exact hz _ false
      · exact hz _ true
  obtain ⟨q,_⟩ := placement f hf old av ∅ (by simpa using size)
  exact ⟨q⟩

theorem clean [Fintype Y] [Nonempty W]
    {G' : SimpleGraph Y} (incl : G'.Copy G)
    (free : (final B I).Free G) (size : Count B I ≤ K)
    (many : ∀ j, Count B I+2 ≤ (G'.neighborFinset j).card)
    (good : ∀ j, ∀ t : Fin 3 → W, Function.Injective t →
      (∀ i, t i ∈ (G'.neighborFinset j).image incl) → Available B G K t) :
    (Inc.graph I).Free G' := by
  rintro ⟨h⟩
  apply free
  apply extend_H (incl.comp h) (fun j => (G'.neighborFinset (h (.inr j))).image incl) size
  · intro j
    rw [card_image_of_injective _ (show Function.Injective incl from incl.injective)]
    exact many _
  · intro j x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact incl.toHom.map_adj ((G'.mem_neighborFinset _ _).mp hy).symm
  · intro x j he
    exact mem_image.mpr ⟨h (.inl x),(G'.mem_neighborFinset _ _).mpr
      (h.toHom.map_adj (show (Inc.graph I).Adj (.inr j) (.inl x) from he)),rfl⟩
  · exact fun j => good (h (.inr j))

end Turaudit.Glue
