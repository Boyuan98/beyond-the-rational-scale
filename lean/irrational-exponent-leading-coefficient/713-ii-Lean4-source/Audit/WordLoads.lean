module

public import Audit.WordPin

/-! Global and individual word budgets in terms of the actual size of each frame index set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}

def stock (T : Tables s G q) (i : Bool) :=
  Fintype.piFinset fun _ : Fin 4 => T.indices (Boards.side i)

theorem stock_size (T : Tables s G q) (i : Bool) :
    (stock T i).card=(T.indices (Boards.side i)).card^4 :=
  Fintype.card_piFinset_const _ _

theorem in_stock (h : w ∈ words T i x y) : w ∈ stock T i :=
  Fintype.mem_piFinset.mpr (sound h).1.tinted

theorem per_pair (T : Tables s G q) (i : Bool) (x y : W) :
    (words T i x y).card ≤
      (T.indices .B).card * ((T.indices .A).card * (T.indices .A).card) := by
  rw [← card_product,← card_product]
  apply card_le_card_of_injOn (fun w => route (decode T i x y w))
  · intro w hw
    have hp := (sound hw).1
    exact mem_product.mpr ⟨hp.slot 2,mem_product.mpr ⟨hp.slot 1,hp.slot 3⟩⟩
  · intro w hw v hv he
    obtain ⟨hp,hx,hy⟩ := sound hw
    obtain ⟨hr,hx',hy'⟩ := sound hv
    rw [← hp.name,← hr.name,hx,hx',hy,hy']
    exact congrArg ((T.book i).word x y) he

def hits (S : Finset W) (w : Spell W) : Prop := ∃ j, w j ∈ S

theorem colour_cost (T : Tables s G q) (i : Bool) (x y : W) (S : Finset W) :
    ((words T i x y).filter (hits S)).card ≤
      4*S.card*((T.indices .B).card * (T.indices .A).card) := by
  let F := fun p : Fin 4 × W => (words T i x y).filter fun w => w p.1=p.2
  let R := (univ : Finset (Fin 4)) ×ˢ S
  have he : R.card=4*S.card := by simp [R]
  have hs : (words T i x y).filter (hits S) ⊆ R.biUnion F := by
    intro w hw
    obtain ⟨ha,j,hj⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨(j,w j),mem_product.mpr ⟨mem_univ _,hj⟩,mem_filter.mpr ⟨ha,rfl⟩⟩
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  rw [← he]
  exact sum_le_card_nsmul R _ _ fun p _ => pin_charge T i x y p.2 p.1

end Turaudit.Transport
