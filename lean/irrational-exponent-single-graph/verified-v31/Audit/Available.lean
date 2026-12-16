module

public import Audit.FinalGraph
public import Audit.Adaptive

/-! Ordered availability in an arbitrary simple graph. A copy has to
avoid a requested set of other vertices. We count only its new vertices
against the next request. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Glue
open SimpleGraph Finset
open scoped Classical
variable {U V P L E W : Type*}

abbrev Rest (B : Block U V) := Inside B ⊕ V

def label (B : Block U V) : Rest B → U ⊕ V
  | .inl x => .inl x.val
  | .inr j => .inr j

theorem label_inj (B : Block U V) : Function.Injective (label B) := by
  rintro (x|j) (x'|j') <;> simp [label,Subtype.val_inj]

theorem away_tag (B : Block U V) (z : Rest B) (i : Fin 3) : label B z ≠ .inl (B.tag i) := by
  cases z with
  | inl x => exact fun h => x.property ⟨i,(Sum.inl.inj h).symm⟩
  | inr j => exact Sum.inr_ne_inl

def Available (B : Block U V) (G : SimpleGraph W) (K : ℕ) (t : Fin 3 → W) :=
  ∀ S : Finset W, S.card ≤ K → (∀ i, t i ∉ S) →
    ∃ g : (Inc.graph B.inc).Copy G, (∀ i, g (.inl (B.tag i))=t i) ∧ ∀ z, g z ∉ S

def Pattern (B : Block U V) (G : SimpleGraph W) (t : Fin 3 → W) (f : Rest B → W) :=
  ∃ g : (Inc.graph B.inc).Copy G, (∀ i, g (.inl (B.tag i))=t i) ∧
    ∀ z, g (label B z)=f z

variable {B : Block U V} {G : SimpleGraph W} {K : ℕ} {t : Fin 3 → W}

theorem Available.valid (h : Available B G K t) :
    Sample.valid K (Pattern B G t) := by
  intro S hs
  let T := univ.image t
  obtain ⟨g,hg,ha⟩ := h (S \ T) ((card_le_card sdiff_subset).trans hs)
    (fun i e => (mem_sdiff.mp e).2 (mem_image_of_mem t (mem_univ i)))
  refine ⟨g ∘ label B,⟨g,hg,fun _ => rfl⟩,g.injective.comp (label_inj B),?_⟩
  intro z hz
  apply ha (label B z)
  apply mem_sdiff.mpr
  refine ⟨hz,?_⟩
  intro e
  obtain ⟨i,_,hi⟩ := mem_image.mp e
  exact away_tag B z i (g.injective (hi.symm.trans (hg i).symm))

theorem available_of_valid (h : Sample.valid K (Pattern B G t)) :
    Available B G K t := by
  intro S hs ht
  obtain ⟨f,⟨g,hg,hf⟩,_,ha⟩ := h S hs
  refine ⟨g,hg,?_⟩
  rintro (u|j)
  · by_cases e : ∃ i, B.tag i=u
    · obtain ⟨i,rfl⟩ := e
      rw [hg]; exact ht _
    · change g (label B (.inl ⟨u,e⟩)) ∉ S
      rw [hf]; exact ha _
  · change g (label B (.inr j)) ∉ S
    rw [hf];exact ha _

abbrev Bundle (P L E : Type*) (B : Block U V) := Point P E B ⊕ Line L E V

def index (B : Block U V) : Bundle P L E B → (P ⊕ L) ⊕ E × Rest B
  | .inl (.inl p) => .inl (.inl p)
  | .inr (.inl j) => .inl (.inr j)
  | .inl (.inr (e,x)) => .inr (e,.inl x)
  | .inr (.inr (e,j)) => .inr (e,.inr j)

def parts (B : Block U V) : Bundle P L E B ≃ (P ⊕ L) ⊕ E × Rest B where
  toFun := index B
  invFun
    | .inl (.inl p) => .inl (.inl p)
    | .inl (.inr j) => .inr (.inl j)
    | .inr (e,.inl x) => .inl (.inr (e,x))
    | .inr (e,.inr j) => .inr (.inr (e,j))
  left_inv := by rintro ((_ |⟨_,_⟩)|(_ |⟨_,_⟩)) <;> rfl
  right_inv := by rintro ((_ |_)|⟨_,(_|_)⟩) <;> rfl

theorem parts_card [Fintype P] [Fintype L] [Fintype E] [Fintype U] [Fintype V] (B : Block U V) :
    Fintype.card (Bundle P L E B) =
      Fintype.card (P ⊕ L)+Fintype.card E*Fintype.card (Rest B) := by
  rw [Fintype.card_congr (parts B),Fintype.card_sum,Fintype.card_prod]

end Turaudit.Glue
