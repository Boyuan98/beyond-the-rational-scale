module

public import Audit.ZeroSteps

/-! Encode fixed-base pairs in the same type as in the large case.
The placeholder centre v is fixed for the whole component. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset Pairing FinCount
open scoped Classical
variable {X I : Type*} (v : X) (A : Option Bool → I) (T : Finset (Step X I))

def make (p : Step X I × Step X I) : Edge X I where
  v := v
  z := p.1.z
  c := A none
  base b := A (some b)
  wit b := if b then p.2.w else p.1.w
  row a b := if b then p.2.r a else p.1.r a

def readAt (b : Bool) (e : Edge X I) : Step X I :=
  ⟨fun a => e.row a b,e.z,e.wit b⟩

def pool := (live T).image (make v A)

theorem read_made {p : Step X I × Step X I} (hp : p ∈ live T) :
    (readAt false (make v A p),readAt true (make v A p))=p := by
  have hz := (twins_mem.mp (mem_filter.mp hp).1).2
  apply Prod.ext
  · rfl
  · change (⟨p.2.r,p.1.z,p.2.w⟩ : Step X I)=p.2
    rw [hz]

theorem pool_count : (pool v A T).card=(live T).card := by
  apply card_image_of_injOn
  intro p hp q hq he
  rw [← read_made v A T hp,he,read_made v A T hq]

theorem at_pool {e : Edge X I} (h : e ∈ pool v A T) :
    e.v=v ∧ bases e=A ∧ (∀ b, readAt b e ∈ T) ∧
    (∀ a, Function.Injective (e.row a)) ∧ Function.Injective e.wit := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  have hh := read_made v A T hp
  have ha := (twins_mem.mp (mem_filter.mp hp).1).1
  have hf := (mem_filter.mp hp).2
  refine ⟨rfl,by funext a;cases a <;> rfl,?_,?_,?_⟩
  · rw [← hh] at ha
    rintro (_|_)
    · exact ha.1
    · exact ha.2
  · intro a
    rintro (_|_) (_|_) <;> simp [make,hf.2 a,(hf.2 a).symm]
  · rintro (_|_) (_|_) <;> simp [make,hf.1,hf.1.symm]

variable {v A T}

theorem recover {b : Bool} {e f : Edge X I}
    (he : e ∈ pool v A T) (hf : f ∈ pool v A T)
    (u : readAt b e=readAt b f) (w : readAt (!b) e=readAt (!b) f) : e=f := by
  have hv := (at_pool _ _ _ he).1.trans (at_pool _ _ _ hf).1.symm
  have hb := (at_pool _ _ _ he).2.1.trans (at_pool _ _ _ hf).2.1.symm
  have hc : e.c=f.c := congrFun hb none
  have ha : e.base=f.base := funext fun i => congrFun hb (some i)
  have hz : e.z=f.z := congrArg Step.z u
  have hw : e.wit=f.wit := both (b:=b) (congrArg Step.w u) (congrArg Step.w w)
  have hr : e.row=f.row := funext fun a =>
    both (b:=b) (congrFun (congrArg Step.r u) a) (congrFun (congrArg Step.r w) a)
  cases e
  cases f
  congr

def pack (v : X) (A : Option Bool → I) (xy : X × X) : State X I :=
  (v,A (some false),A (some true),A none,xy)

theorem count_states {R : Bool → Finset X} (h : ∀ e ∈ T, ∀ b, e.r b ∈ R b)
    (v : X) (A : Option Bool → I) (b : Bool) :
    ((pool v A T).image (state b)).card ≤ (R b).card^2 := by
  have hs : (pool v A T).image (state b) ⊆ ((R b) ×ˢ R b).image (pack v A) := by
    intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    obtain ⟨hv,hb,hr,_⟩ := at_pool v A T he
    refine mem_image.mpr ⟨(e.row b false,e.row b true),
      mem_product.mpr ⟨h _ (hr false) b,h _ (hr true) b⟩,?_⟩
    rw [← hv,← hb]
    rfl
  exact ((card_le_card hs).trans card_image_le).trans (by rw [card_product,sq])

end Turaudit.Low
