module

public import Audit.RectUniform

/-! Ordered triples, their distinct part and their common neighbourhoods. Every quantity is local to one incidence table. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Cubic
open Finset SimpleGraph Rect
open scoped Classical
abbrev Tri (W : Type*) := W × W × W

variable {W : Type*} (S : Finset W)

def full := S ×ˢ S ×ˢ S
def distinct (p : Tri W) := p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2
def ordered := (full S).filter distinct
def vec (p : Tri W) : Fin 3 → W := ![p.1,p.2.1,p.2.2]

theorem in_full {p : Tri W} : p ∈ full S ↔ p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S := by
  simp [full]

theorem in_ordered {p : Tri W} : p ∈ ordered S ↔ p ∈ full S ∧ distinct p := mem_filter

theorem vec_in {p : Tri W} (hp : p ∈ full S) (i : Fin 3) : vec p i ∈ S := by
  obtain ⟨hx,hy,hz⟩ := (in_full _).mp hp
  fin_cases i <;> assumption

theorem vec_inj {p : Tri W} (hp : distinct p) : Function.Injective (vec p) := by
  obtain ⟨hx,hy,hz⟩ := hp
  intro i j
  fin_cases i <;> fin_cases j <;> simp [vec,hx,hy,hz,hx.symm,hy.symm,hz.symm]

theorem full_card : (full S).card=S.card^3 := by simp [full]; ring

theorem ordered_card : (ordered S).card=S.card.descFactorial 3 := by
  have he : ordered S = Pairing.choices S fun x => Pairing.choices (S.erase x)
      fun y => (S.erase x).erase y := by
    ext ⟨x,y,z⟩
    simp only [in_ordered,in_full,distinct,Pairing.mem_choices,mem_erase]
    grind
  rw [he,Pairing.card_choices]
  have hs : ∀ x ∈ S, (Pairing.choices (S.erase x) (fun y => (S.erase x).erase y)).card =
      (S.card-1)*(S.card-2) := by
    intro x hx
    rw [Pairing.card_choices]
    have hy : ∀ y ∈ S.erase x, ((S.erase x).erase y).card = S.card-2 := by
      intro y h
      rw [card_erase_of_mem h,card_erase_of_mem hx]
      omega
    rw [sum_congr rfl hy,sum_const,smul_eq_mul,card_erase_of_mem hx]
  rw [sum_congr rfl hs,sum_const,smul_eq_mul]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero]
  ring

theorem ordered_covers (k : ℕ) : k^3 ≤ k.descFactorial 3 + 3*k^2 := by
  match k with
  | 0 | 1 => decide
  | n+2 =>
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero]
    rw [show n+2-1=n+1 by omega,show n+2-2=n by omega]
    ring_nf
    omega

variable [Fintype W] (J : Reln W)

def fibre (p : Tri W) := univ.filter fun z =>
  distinct p ∧ J p.1 z ∧ J p.2.1 z ∧ J p.2.2 z

theorem in_fibre {p : Tri W} {z : W} : z ∈ fibre J p ↔
    distinct p ∧ J p.1 z ∧ J p.2.1 z ∧ J p.2.2 z := by simp [fibre]

theorem hits_row {p : Tri W} {z : W} (hz : z ∈ fibre J p) (i : Fin 3) :
    J (vec p i) z := by
  obtain ⟨_,hx,hy,hz⟩ := (in_fibre _).mp hz
  fin_cases i <;> assumption

theorem fibre_entry {p : Tri W} {z : W} :
    z ∈ fibre J p ↔ p ∈ ordered (nb (rev J) z) := by
  rw [in_fibre,in_ordered,in_full,in_nb,in_nb,in_nb]
  exact and_comm

end Turaudit.Cubic
