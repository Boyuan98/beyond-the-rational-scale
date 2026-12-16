module

public import Audit.WordCount

/-! Given a fixed colour in one slot, the middle right index and the opposite left index determine the word at the prescribed pair. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Transport
open SimpleGraph Finset Boards Wire
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K m : ℕ}
    {s : UnitScale} {T : Tables s G q} {i : Bool} {x y z a b : W}
variable {w : Spell W} {p r : Track W}

def decode (T : Tables s G q) (i : Bool) (x y : W) (w : Spell W) : Track W :=
  if h : AtPair T i w x y then Classical.choose h else fun _ => x

theorem sound (h : w ∈ words T i x y) :
    Reads T i w (decode T i x y w) ∧ decode T i x y w 0=x ∧ decode T i x y w 4=y := by
  have ht := word_mem.mp h
  unfold decode
  rw [dite_eq_left ht]
  exact Classical.choose_spec ht

def rest (j : Fin 4) : Fin 5 := if pathA j=1 then 3 else 1

theorem fixed_slot {w' : Spell W} (h : Reads T i w p) (g : Reads T i w' r)
    (h₀ : p 0=r 0) (h₄ : p 4=r 4) (h₂ : p 2=r 2) {j : Fin 4}
    (hr : p (rest j)=r (rest j)) (hc : w j=w' j) : w=w' := by
  have hb : p (pathB j)=r (pathB j) := by
    fin_cases j
    · exact h₀
    · exact h₂
    · exact h₂
    · exact h₄
  obtain ⟨h₁,he⟩ := h.cell j
  obtain ⟨h₃,hf⟩ := g.cell j
  rw [hb] at h₁ he
  have ha := (T.book i).row h₁ h₃ ((he.trans hc).trans hf.symm)
  have ht : p 1=r 1 ∧ p 3=r 3 := by
    fin_cases j
    · exact ⟨ha,hr⟩
    · exact ⟨ha,hr⟩
    · exact ⟨hr,ha⟩
    · exact ⟨hr,ha⟩
  have hp : p=r := by
    funext k
    fin_cases k
    · exact h₀
    · exact ht.1
    · exact h₂
    · exact ht.2
    · exact h₄
  rw [← h.name,hp,g.name]

theorem rest_slot (j : Fin 4) : axisFor (rest j)=.A := by fin_cases j <;> rfl

theorem pin_charge (T : Tables s G q) (i : Bool) (x y z : W) (j : Fin 4) :
    ((words T i x y).filter fun w => w j=z).card ≤
      (T.indices .B).card * (T.indices .A).card := by
  rw [← card_product]
  apply card_le_card_of_injOn fun w => (decode T i x y w 2,decode T i x y w (rest j))
  · intro w hw
    have h := (sound (mem_filter.mp hw).1).1
    have hu := h.slot (rest j)
    rw [rest_slot] at hu
    exact mem_product.mpr ⟨h.slot 2,hu⟩
  · intro w hw v hv he
    obtain ⟨hw,hw'⟩ := mem_filter.mp hw
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨ha,h₀,h₄⟩ := sound hw
    obtain ⟨hb,h₀',h₄'⟩ := sound hv
    exact fixed_slot ha hb (h₀.trans h₀'.symm) (h₄.trans h₄'.symm)
      (Prod.mk.inj he).1 (Prod.mk.inj he).2 (hw'.trans hv'.symm)

end Turaudit.Transport
