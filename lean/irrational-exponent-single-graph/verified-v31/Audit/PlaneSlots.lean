module

public import Audit.ReadoutBase

/-! The five constants, the input with its six dependent entries, the 106 zeroes and the k-118 unrestricted coordinates in §4.3. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.PlaneModel
open Finset Module Readout
open scoped Classical
variable {k : ℕ} {L F : Type} [Field L] [Field F]

structure Slots (k : ℕ) (L : Type) where
  head : Header L
  arg : L
  ent : Entry L
  tail : Fin (k-118) → L

def Slots.prefix (v : Slots k L) : ℕ → L
  | 0 => v.head.g
  | 1 => v.head.z
  | 2 => v.head.a
  | 3 => v.head.w
  | 4 => v.head.target
  | 5 => v.arg
  | 6 => v.ent.next
  | 7 => v.ent.u
  | 8 => v.ent.v
  | 9 => v.ent.tag 0
  | 10 => v.ent.tag 1
  | 11 => v.ent.tag 2
  | _ => 0

def Slots.fill (v : Slots k L) (i : Fin k) :=
  if h : i.val<118 then v.prefix i.val else v.tail ⟨i.val-118,by omega⟩

def unpack (hk : 118≤k) (v : Fin k → L) : Slots k L where
  head := ⟨v ⟨0,by omega⟩,v ⟨1,by omega⟩,v ⟨2,by omega⟩,v ⟨3,by omega⟩,v ⟨4,by omega⟩⟩
  arg := v ⟨5,by omega⟩
  ent := ⟨v ⟨6,by omega⟩,v ⟨7,by omega⟩,v ⟨8,by omega⟩,fun i => v ⟨9+i.val,by omega⟩⟩
  tail := fun i => v ⟨118+i.val,by omega⟩

theorem Slots.read (hk : 118≤k) (v : Slots k L) : unpack hk v.fill=v := by
  have ht : (unpack hk v.fill).tail=v.tail := by
    funext i
    change v.fill ⟨118+i.val,by omega⟩=v.tail i
    rw [fill,dite_eq_right (by exact Nat.not_lt.mpr (Nat.le_add_right _ _))]
    apply congrArg v.tail
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  have hb : (unpack hk v.fill).ent.tag=v.ent.tag := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨h,x,⟨a,b,c,t⟩,l⟩ := v
  exact congrArg₂ (fun a b => Slots.mk h x (Entry.mk _ _ _ a) b) hb ht

def Slots.via (φ : L → F) (v : Slots k L) : Slots k F :=
  ⟨v.head.map φ,φ v.arg,v.ent.map φ,φ ∘ v.tail⟩

omit [Field L] [Field F] in
theorem unpack_via (hk : 118≤k) (φ : L → F) (v : Fin k → L) :
    unpack hk (φ ∘ v)=(unpack hk v).via φ := rfl

end Turaudit.PlaneModel
