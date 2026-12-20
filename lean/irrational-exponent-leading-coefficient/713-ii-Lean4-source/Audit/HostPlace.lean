module

public import Audit.WireInjective

/-! From a table-valid placement to an actual ordinary copy. The proof
deduplicates physical observation lines, accounts for the planted leaves,
and reserves at most one first coordinate for each root line. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector Finset
open scoped Classical
variable {n : ℕ} {A X E P L Q M I R : Type*}
  {D : Specs n A X} {t : Forest X E P L} {J : Q → M → Prop}

def map3 (x : I → Q) (w : Triple I) : Triple Q := (x w.1, x w.2.1, x w.2.2)

theorem map3_inj {x : I → Q} (hx : Function.Injective x) : Function.Injective (map3 x) := by
  rintro ⟨p,a,b⟩ ⟨q,c,d⟩ h
  simp only [map3,Prod.mk.injEq] at h ⊢
  exact ⟨hx h.1,hx h.2.1,hx h.2.2⟩

theorem sum_inj {f : I → Q} {g : R → Q} (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (i|j) (k|l) h
  · exact congrArg Sum.inl (hf h)
  · exact False.elim (hd i l h)
  · exact False.elim (hd k j h.symm)
  · exact congrArg Sum.inr (hg h)

structure Table (J : Q → M → Prop) where
  fr : Frame → M
  tab : Set (Triple Q)
  line : Triple Q → M
  fr_inj : Function.Injective fr
  other : ∀ w ∈ tab, ∀ f, fr f ≠ line w
  inj : Set.InjOn line tab
  witness : ∀ w ∈ tab, ∀ z, member z w → J z (line w)

def Table.reserves (U : Table J) (r : L → M) (S : Finset Q) :=
  ∀ w ∈ U.tab, ∀ j, U.line w=r j → w.1 ∈ S

theorem Table.reserve [Fintype L] (U : Table J) (r : L → M) :
    ∃ S : Finset Q, S.card ≤ Fintype.card L ∧ U.reserves r S := by
  let T := {j : L // ∃ w ∈ U.tab, U.line w=r j}
  have h : ∀ j : T, ∃ w ∈ U.tab, U.line w=r j.val := fun j => j.property
  choose w hw he using h
  refine ⟨univ.image (fun j => (w j).1),card_image_le.trans ?_,?_⟩
  · rw [card_univ]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  · intro z hz j hj
    let a : T := ⟨j,z,hz,hj⟩
    have hza : w a = z := U.inj (hw a) hz ((he a).trans hj.symm)
    exact mem_image.mpr ⟨a,mem_univ _,congrArg Prod.fst hza⟩

def flexible : Index n A X E → Prop
  | .priv _ _ | .inner _ _ _ | .path _ _ _ => True
  | _ => False

def planted : Obs n A X E → Prop
  | .leaf _ _ => True
  | _ => False

theorem new_first (o : Obs n A X E) (h : ¬ planted o) :
    flexible (triple D t o).1 := by
  rcases o with ⟨e,b⟩|p|⟨u,i,b⟩|⟨u,i,j⟩
  · exact False.elim (h trivial)
  · trivial
  · simp only [triple]
    unfold left
    split <;> unfold state <;> split <;> first | trivial | split <;> trivial
  · trivial

structure Placed (D : Specs n A X) (t : Forest X E P L) (U : Table J) (S : Finset Q)
    (x : Index n A X E → Q) (y : P → Q) (r : L → M) : Prop where
  inj : Function.Injective x
  yinj : Function.Injective y
  rinj : Function.Injective r
  apart : ∀ i j, x i ≠ y j
  off : ∀ f j, U.fr f ≠ r j
  mark : U.reserves r S
  fresh : ∀ i, flexible i → x i ∉ S
  frame : ∀ i f, takes D i f → J (x i) (U.fr f)
  valid : ∀ o, map3 x (triple D t o) ∈ U.tab
  leaf : ∀ o, planted o → ∀ j, U.line (map3 x (triple D t o)) ≠ r j
  root : ∀ e p, t.root e = some p → J (y p) (U.line (map3 x (triple D t (.leaf e false))))
  parent : ∀ p j, t.parent p = some j → J (y p) (r j)

variable {U : Table J} {S : Finset Q} {x : Index n A X E → Q} {y : P → Q} {r : L → M}

def physical (t : Forest X E P L) (D : Specs n A X) (U : Table J)
    (x : Index n A X E → Q) (o : Obs n A X E) := U.line (map3 x (triple D t o))

theorem Placed.obs_inj (h : Placed D t U S x y r) : Function.Injective (physical t D U x) :=
  fun o p e => triple_injective _ _ (map3_inj h.inj (U.inj (h.valid o) (h.valid p) e))

theorem Placed.disjoint (h : Placed D t U S x y r) (o : Obs n A X E) (j : L) :
    physical t D U x o ≠ r j := by
  by_cases e : planted o
  · exact h.leaf o e j
  intro he
  exact h.fresh _ (new_first o e) (h.mark _ (h.valid o) j he)

def Placed.copy (h : Placed D t U S x y r) : (H D t).Copy (Inc.graph J) := by
  apply Inc.incidenceCopy (I:=incidence D t) (J:=J) (Sum.elim x y)
    (Sum.elim U.fr (Sum.elim (physical t D U x) r))
    (sum_inj h.inj h.yinj h.apart)
  · apply sum_inj U.fr_inj (sum_inj h.obs_inj h.rinj h.disjoint)
    rintro f (o|j)
    · exact U.other _ (h.valid o) f
    · exact h.off f j
  · rintro (i|p) (f|o|j) ha
    · exact h.frame i f ha
    · apply U.witness _ (h.valid o)
      change member i (triple D t o) at ha
      rcases ha with e|e|e
      · exact .inl (congrArg x e)
      · exact .inr (.inl (congrArg x e))
      · exact .inr (.inr (congrArg x e))
    · exact False.elim ha
    · exact False.elim ha
    · rcases o with ⟨e,b⟩|p'|⟨u,k,b⟩|⟨u,k,b⟩
      · cases b
        · exact h.root e p ha
        · exact False.elim ha
      all_goals exact False.elim ha
    · exact h.parent p j ha

end Turaudit.Wire
