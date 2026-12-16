module

public import Audit.CatalogSheet

/-! Check every ownership field consumed by the embedding and the model-side extraction. All graphs are fixed before any host order or placement. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Catalog
open SimpleGraph Finset PG Module Selector
open scoped Classical
variable {A X E P L : Type} {n m : ℕ}
variable {u : Script A X E P L} {M : Model} {C : Set Model}
variable {F : Sheet n m} {i : Fin n}

theorem slots (F : Sheet n m) : Function.Injective (ForestFill.slot (trees F)) := by
  rintro ⟨⟨i,e⟩,b⟩ ⟨⟨j,f⟩,c⟩ h
  change ForestFill.slot (trees F) (leaf F i e,b)=ForestFill.slot (trees F) (leaf F j f,c) at h
  rw [slot_at,slot_at] at h
  have hh : i=j := congrArg (fun x : Names F => x.1) h
  subst j
  have he := (F i).2.apart (name_inj F i h)
  exact congrArg (fun z : Es (F i) × Bool => (leaf F i z.1,z.2)) he

theorem rooted (F : Sheet n m) : Wire.Rooted (trees F) := by
  constructor
  · rintro ⟨i,j⟩
    obtain ⟨e,he⟩ := (F i).2.rooted.1 j
    exact ⟨leaf F i e,by simp [leaf,trees,he]⟩
  · rintro ⟨i,l⟩
    obtain ⟨j,hj⟩ := (F i).2.rooted.2 l
    exact ⟨point F i j,by simp [point,trees,hj]⟩

def family (F : Sheet n m) : Wire.Family (claims F) (trees F) where
  var x := x.1
  leaf x := x.1
  point x := x.1
  line x := x.1
  dummy i := ⟨i,none⟩
  extra i := ⟨i,none⟩
  var_test _ _ := rfl
  new_var _ := rfl
  extra_test _ := rfl
  extra_kind _ := rfl
  extra_arg _ _ := rfl
  old_arg := by
    rintro ⟨i,_|a⟩ j he
    · exact (he rfl).elim
    · simp [claims]
  leaf_vars e := ⟨rfl,rfl,by simp [trees],by simp [trees]⟩
  leaf_unique := slots F
  leaf_owner := by
    rintro ⟨i,e⟩ j hj
    obtain ⟨x,_,rfl⟩ := attach (Y:=fun i => Ps (F i)) (i:=i) (s:=(F i).2.tree.root e) hj
    rfl
  point_owner := by
    rintro ⟨i,p⟩ l hl
    obtain ⟨x,_,rfl⟩ := attach (Y:=fun i => Ls (F i)) (i:=i) (s:=(F i).2.tree.parent p) hl
    rfl
  rooted := rooted F

abbrev book (C : Set Model) (m : ℕ) := family (list C m)

def pattern (C : Set Model) (m : ℕ) := Wire.H (claims (list C m)) (trees (list C m))

theorem connected (C : Set Model) (m : ℕ) : (pattern C m).Connected :=
  Wire.connected _ _ (rooted _)

end Turaudit.Catalog
