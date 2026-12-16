module

public import Audit.TableDouble

/-! Fix the fourth frame line, using the uniqueness of each remaining common point. The common pool will later be split into two tables. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
variable {P : Pencil G q} {j l z : W} {i t : Fin 3}

structure Fourth (P : Pencil G q) where
  line : W
  valid : line ∈ P.J
  pool : Finset W
  mark : W → W
  good : ∀ j ∈ pool, ((j,line),mark j) ∈ P.meetings

def Pencil.along (P : Pencil G q) (l : W) := slice P.meetings (fun e => e.1.2) l

theorem Pencil.unique_meet (P : Pencil G q) (l : W) :
    Set.InjOn (fun e : (W × W) × W => e.1.1) (P.along l : Set _) := by
  rintro ⟨⟨j,d⟩,x⟩ hx ⟨⟨j',d'⟩,y⟩ hy he
  obtain ⟨hx,hd⟩ := FinCount.mem.mp hx
  obtain ⟨hy,hd'⟩ := FinCount.mem.mp hy
  change d=l at hd
  change d'=l at hd'
  change j=j' at he
  subst d d' j'
  obtain ⟨_,_,hx,hx',ht⟩ := P.meets.mp hx
  obtain ⟨_,_,hy,hy',_⟩ := P.meets.mp hy
  have h := ht.unique (P.mark_mem.mp hx).1.symm (P.mark_mem.mp hx').1.symm
    (P.mark_mem.mp hy).1.symm (P.mark_mem.mp hy').1.symm
  rw [h]

theorem Pencil.fourth (hne : P.J.Nonempty) :
    ∃ B : Fourth P, P.meetings.card ≤ P.J.card * B.pool.card := by
  have ht : ∀ e ∈ P.meetings, e.1.2 ∈ P.J := by
    rintro ⟨⟨i,j⟩,z⟩ h
    exact (P.meets.mp h).2.1
  obtain ⟨l,hl,hm⟩ := FinCount.average ht hne
  let S := (P.along l).image fun e => e.1.1
  have he : ∀ j ∈ S, ∃ z, ((j,l),z) ∈ P.meetings := by
    intro j h
    obtain ⟨⟨⟨i,d⟩,z⟩,ha,hj⟩ := mem_image.mp h
    obtain ⟨hb,hd⟩ := FinCount.mem.mp ha
    change d=l at hd
    change i=j at hj
    subst i d
    exact ⟨z,hb⟩
  have : Nonempty W := ⟨l⟩
  choose! z hz using he
  refine ⟨⟨l,hl,S,z,hz⟩,hm.trans (Nat.mul_le_mul_left _ ?_)⟩
  exact (card_image_of_injOn (s:=P.along l) (P.unique_meet l)).ge

end Turaudit.Boards
