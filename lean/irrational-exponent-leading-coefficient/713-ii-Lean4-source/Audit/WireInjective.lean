module

public import Audit.Wire

/-! An observation is uniquely identified by its ordered triple of frame indices.
Every triple meets the prescribed frames, in both modes of the word. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Wire
open Selector
open scoped Classical
variable {n : ℕ} {A X E P L : Type*}
  (D : Specs n A X) (t : Forest X E P L)

theorem state_ne_path (u : Use n A X) (i : Fin 1000) (b : Bool)
    (v : Use n A X) (j : Fin 999) (k : Fin 5) :
    state (E:=E) D u i b ≠ .path v j k := by
  unfold state
  split
  · simp
  split <;> simp

theorem left_ne_path (u : Use n A X) (i : Fin 999) (b : Bool)
    (v : Use n A X) (j : Fin 999) (k : Fin 5) :
    left (E:=E) D u i b ≠ .path v j k := by
  unfold left
  split <;> exact state_ne_path _ _ _ _ _ _ _

theorem triple_injective : Function.Injective (triple D t) := by
  rintro (⟨e,b⟩|p|⟨u,i,b⟩|⟨u,i,k⟩) (⟨e',b'⟩|p'|⟨u',i',b'⟩|⟨u',i',k'⟩)
  all_goals
    try cases b
  all_goals
    try cases b'
  all_goals simp [triple, left_ne_path, Ne.symm (left_ne_path _ _ _ _ _ _ _)]
  all_goals grind

theorem state_frame (u : Use n A X) (i : Fin 1000) (b : Bool) :
    mainFrame D (state (E:=E) D u i b) = if i.val%2=0 then .A else .C := by
  unfold state
  split
  · next hi => simp [mainFrame, hi]
  split
  · next hi => simp [mainFrame, hi]
  simp [mainFrame,show i.val-1+1=i.val by omega]

theorem left_frame (u : Use n A X) (i : Fin 999) (b : Bool) :
    mainFrame D (left (E:=E) D u i b) = .A := by
  unfold left
  split <;> rw [state_frame] <;> simp only [Fin.val_castSucc, Fin.val_succ] <;>
    split <;> first | rfl | omega

theorem direction_frame (u : Use n A X) (i : Fin 999) (b : Bool) :
    mainFrame D (direction (E:=E) D u i b) = .C := by
  unfold direction
  split <;> rw [state_frame] <;> simp only [Fin.val_castSucc, Fin.val_succ] <;>
    split <;> first | rfl | omega

theorem triple_frame (o : Obs n A X E) :
    mainFrame D (triple D t o).1 = .A ∧
    mainFrame D (triple D t o).2.1 = .B ∧
    mainFrame D (triple D t o).2.2 = if mode D o then .D else .C := by
  rcases o with ⟨e,b⟩|p|⟨u,i,b⟩|⟨u,i,k⟩
  · cases b <;> exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · cases b <;> exact ⟨left_frame _ _ _ _,rfl,direction_frame _ _ _ _⟩
  · fin_cases k <;> exact ⟨rfl,rfl,rfl⟩

end Turaudit.Wire
