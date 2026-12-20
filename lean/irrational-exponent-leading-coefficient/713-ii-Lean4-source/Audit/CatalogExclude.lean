module

public import Audit.CatalogLinks
public import Audit.AfterTwo

/-! Every incidence model of the chosen class avoids the same fixed pattern, and every ordinary subgraph is eligible for the lower bound. The class and its supply are independent of the list-size threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {F : Sheet n m} {i : Fin n}

def models (C : Set Model) : GraphClass :=
  fun _ G => ∃ M∈C, G ⊑ Inc.graph (onLine M.r)

theorem rejected (h : M∈C) (m : ℕ) :
    (∀ i, ¬ Wire.Feasible (book C m) (onLine M.r) M.r i) ∧
    (∀ i, ¬ Wire.Feasible (book C m) (fun j x => onLine M.r x j) M.r.dual i) := by
  constructor
  · intro i hi
    exact fails C m i ⟨M,h,.inl (read _ i M hi)⟩
  · intro i hi
    exact fails C m i ⟨M,h,.inr (read _ i M.dual hi)⟩

theorem avoids (h : M∈C) (hm : 3 ≤ m) :
    (pattern C m).Free (Inc.graph (onLine M.r)) := by
  obtain ⟨h₁,h₂⟩ := rejected h m
  exact Wire.free (book C m) M.r (positive C hm) M.dim (fun _ _ => id) h₁ h₂

theorem field_model (m : ℕ) {v : ℕ} {G : SimpleGraph (Fin v)} (hg : models C v G) :
    Wire.fieldModels (book C m) v G := by
  obtain ⟨M,hM,hs⟩ := hg
  exact ⟨M.K,M.V,M.Pt,M.Ln,M.field,M.add,M.mod,M.fd,onLine M.r,M.r,hs,M.dim,fun _ _ => Iff.rfl,rejected hM m⟩

theorem model_supply (m : ℕ) {k J p₀ : ℕ} {c : ℝ}
    (hs : Supply (models C) k J p₀ c) : Supply (Wire.fieldModels (book C m)) k J p₀ c := by
  intro j hj p hp
  obtain ⟨v,G,hv,hg,he⟩ := hs j hj p hp
  exact ⟨v,G,hv,field_model m hg,he⟩

theorem full_free {a v : ℕ} (ha : R0.Legal a) (hm : 3 ≤ m)
    {G : SimpleGraph (Fin v)} (hg : models C v G) :
    (Wire.F ha (claims (list C m)) (trees (list C m))).Free G :=
  Wire.fieldModels_free ha (book C m) (positive C hm) _ _ (field_model m hg)

end Turaudit.Catalog
