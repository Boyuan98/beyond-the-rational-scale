module

public import Audit.CycleBand

/-! Make the actual board from the two dyadic codegree bands. No orientation condition enters the complete cycle set. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.CycleGroup
open Finset SimpleGraph Rect High Pairing
open scoped Classical
variable {W : Type*} [Fintype W] {H : Reln W} {J : SimpleGraph W}
    {x y i c : W} {p q : W × W} {a d j K : ℕ}

def peak (H : Reln W) := univ.sup (deg H)

theorem peak_le (h : Inside J H) (hk : ∀ x, J.degree x ≤ K) : peak H ≤ K :=
  Finset.sup_le fun x _ => (h.degree x).trans (hk x)

theorem intersection (hp : (x,y) ∈ band H a) : nb H x ∩ nb H y = code H (x,y) := by
  ext z
  rw [mem_inter,in_nb,in_nb,in_code]
  exact (and_iff_right (band_ne hp)).symm

def board (H : Reln W) (a d : ℕ) : Board W W where
  N := nb H
  sel x := univ.filter (fun y => (x,y) ∈ band H a)
  u := peak H
  d := wall a
  p := wall d
  width v := le_sup (f:=deg H) (mem_univ v)
  width_sel v x hx := by
    have hp := (mem_filter.mp hx).2
    rw [intersection hp]
    exact (band_range hp).1

theorem underlying (H : Reln W) (a d : ℕ) : tableOf (board H a d) = H := by
  funext x y
  exact propext (in_nb H)

theorem frames_eq (H : Reln W) (a d : ℕ) :
    Steps.frames (board H a d)=band H a := by
  ext ⟨x,y⟩
  simp only [Steps.frames,mem_choices,mem_univ,true_and,board,mem_filter]

theorem marks_eq (H : Reln W) (a d : ℕ) :
    (Steps.marks (board H a d)).card=weight H a := by
  rw [Steps.marks,card_choices,frames_eq]
  apply sum_congr rfl
  rintro ⟨x,y⟩ h
  exact congrArg Finset.card (intersection h)

theorem lines_eq (a : ℕ) (h : (i,c) ∈ band (rev H) d) :
    lines (board H a d) i c=code (rev H) (i,c) := by
  ext z
  simp only [lines,mem_filter,mem_univ,true_and,board,in_nb,in_code,rev]
  exact (and_iff_right (band_ne h)).symm

theorem panel (H : Reln W) (a d : ℕ) : Pick.Panel (board H a d) (group H a d) := by
  constructor
  · intro v z i c ht
    obtain ⟨hp,hq,_,hic,hvi,hvc,hzi,hzc⟩ := mem_group.mp ht
    refine ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,(band_ne hp).symm,hic.symm,
      (in_nb _).mpr hvi,(in_nb _).mpr hvc,?_⟩
    rw [short,lines_eq a hq,ite_eq_left (show (code (rev H) (i,c)).card ≤
      (board H a d).p from (band_range hq).1)]
    exact (in_code _).mpr ⟨hic,hzi,hzc⟩
  · intro v z i c ht
    obtain ⟨hp,hq,hvz,hic,hvi,hvc,hzi,hzc⟩ := mem_group.mp ht
    exact mem_group.mpr ⟨hp,swap_band hq,hvz,hic.symm,hvc,hvi,hzc,hzi⟩
  · intro v z i c ht y hy h₁ h₂
    obtain ⟨_,hq,_,hic,hvi,hvc,_⟩ := mem_group.mp ht
    have hp : (v,y) ∈ band H a := (mem_filter.mp hy).2
    exact mem_group.mpr ⟨hp,hq,band_ne hp,hic,hvi,hvc,(in_nb _).mp h₁,(in_nb _).mp h₂⟩

end Turaudit.CycleGroup
