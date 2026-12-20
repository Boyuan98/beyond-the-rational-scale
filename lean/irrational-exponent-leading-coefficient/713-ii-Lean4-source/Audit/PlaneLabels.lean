module

public import Audit.PlaneTower
public import Audit.PlaneSlots

/-! All admissible slopes, inputs and free coordinates give distinct actual lines. The argument uses the inverse trace transform for each individual slope. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Readout
open scoped Classical
variable {k : ℕ} (T : Tower k)
def Tower.slopes : Finset T.K := univ \ univ.image (algebraMap T.a.L T.K)

theorem Tower.slopes_count :
    T.slopes.card=Fintype.card T.K-Fintype.card T.a.L := by
  rw [slopes,card_sdiff_of_subset (subset_univ _),
    card_image_of_injective _ (algebraMap T.a.L T.K).injective,card_univ,card_univ]

theorem Tower.off (x : ↥T.slopes) : Off T.a.L x.val := by
  intro a ha
  exact (mem_sdiff.mp x.property).2 (Transport.on_image.mpr ⟨a,mem_univ _,ha⟩)

abbrev Tower.Label := ↥T.slopes × ↥T.a.t.S × (Fin (k-118) → T.a.L)

def Tower.slots (l : T.Label) : Slots k T.a.L :=
  ⟨T.a.t.h,l.2.1,T.a.t.row l.2.1,l.2.2⟩

theorem Tower.bijective (x : ↥T.slopes) :
    Function.Bijective (vector T.a.L k x.val) :=
  vector_bijective T.dim T.prime (T.off x)

def Tower.line (l : T.Label) : T.K × T.K :=
  (l.1.val,((T.bijective l.1).2 (T.slots l).fill).choose)

theorem Tower.coordinates (l : T.Label) :
    vector T.a.L k (T.line l).1 (T.line l).2=(T.slots l).fill :=
  ((T.bijective l.1).2 (T.slots l).fill).choose_spec

theorem Tower.unpacked (l : T.Label) :
    unpack T.wide (vector T.a.L k (T.line l).1 (T.line l).2)=T.slots l := by
  rw [T.coordinates,Slots.read]

theorem Tower.injective : Function.Injective T.line := by
  intro l m he
  have hs : T.slots l=T.slots m := by rw [←T.unpacked,←T.unpacked,he]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
    (Prod.ext (Subtype.ext (congrArg Slots.arg hs)) (congrArg Slots.tail hs))

end Turaudit.PlaneModel
