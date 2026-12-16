module

public import Audit.WordPaint

/-! A cyclic shift by zero or one makes the first departure be from the left. Derive the parity of all 1000 departures explicitly. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
abbrev Time := Fin 1000
abbrev Step := Fin 999

def Next (i j : Time) := i.val+1=j.val ∨ (i.val+1=1000 ∧ j.val=0)

def shift (b : Bool) (i : Time) : Time :=
  if b then if h : i.val=999 then 0 else ⟨i.val+1,by omega⟩ else i

theorem shift_inj (b : Bool) : Function.Injective (shift b) := by
  cases b
  · exact fun _ _ h => h
  intro i j h
  simp only [shift,ite_true] at h
  split at h <;> split at h <;> simp only [Fin.ext_iff,Fin.val_zero] at * <;> omega

theorem shift_next (b : Bool) {i j : Time} (h : Next i j) : Next (shift b i) (shift b j) := by
  cases b
  · exact h
  unfold Next at *
  have aux (t : Time) :
      (t.val=999 ∧ (shift true t).val=0) ∨ (t.val≠999 ∧ (shift true t).val=t.val+1) := by
    by_cases he : t.val=999
    · exact Or.inl ⟨he,by simp [shift,he]⟩
    exact Or.inr ⟨he,by simp [shift,he]⟩
  have hi := aux i
  have hj := aux j
  omega

def parity (t : Time) : Bool := if t.val%2=0 then false else true

theorem parity_flip (t : Step) : (!parity t.castSucc)=parity t.succ := by
  simp only [parity,Fin.val_castSucc,Fin.val_succ]
  split <;> split <;> first | rfl | omega

theorem departure {b : Time → Bool} (hb : ∀ i j, Next i j → (!b i)=b j) :
    ∀ i, b (shift (b 0) i)=parity i := by
  have start : b (shift (b 0) 0)=false := by
    cases he : b 0
    · exact he
    have ht := hb 0 1 (Or.inl rfl)
    rw [he] at ht
    exact ht.symm
  intro t
  induction t using Fin.induction with
  | zero => exact start
  | succ i ih =>
    have ht := hb _ _ (shift_next (b 0) (i:=i.castSucc) (j:=i.succ) (Or.inl rfl))
    rw [ih,parity_flip] at ht
    exact ht.symm

end Turaudit.Transport
