module

public import Audit.StepSurvey

/-! Count the retained steps first by (v,i,z), then by (v,z). The first bound only needs a local upper bound on C at the finer pole and witness, so is valid under any prior filtering. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Steps
open Finset SimpleGraph Pairing Cubic Rect High
open scoped Classical
variable {W : Type*} [Fintype W] {D : Board W W} {S : Finset (Step W)} {P d w : ℕ}
    {g B : ℕ} {Γ : Finset (Square W)} {L : W → W → Finset (W × W)}

def frames (D : Board W W) := choices univ D.sel
def marks (D : Board W W) := choices (frames D) (fun q => D.N q.1 ∩ D.N q.2)
def poles (D : Board W W) := choices (frames D) fun p => D.N p.1 ×ˢ D.N p.1
def frame (u : Step W) := (u.q.v,u.q.z)
def mark (u : Step W) := (frame u,u.i)
def pairArg (u : Step W) := ((u.q.A,u.x),(u.q.B,u.y))
def coords (q : Colour.Tuple W W) := ((q.v,q.z),(q.A,q.B))

theorem in_mark (hc : Cyclic D Γ L B g) {u : Step W} (h : Action L u) : mark u ∈ marks D := by
  have hz := h none
  exact mem_choices.mpr ⟨mem_choices.mpr ⟨mem_univ _,hc.chosen _ _ _ _ hz⟩,
    mem_inter.mpr ⟨hc.witness _ _ _ _ hz,(on_short _ (hc.line _ _ _ _ hz)).1⟩⟩

theorem in_pole (hc : Cyclic D Γ L B g) {u : Step W} (h : Action L u) :
    coords u.q ∈ poles D :=
  mem_choices.mpr ⟨(mem_choices.mp (in_mark hc h)).1,
    mem_product.mpr ⟨hc.point _ _ _ _ (h (some false)),hc.point _ _ _ _ (h (some true))⟩⟩

theorem label_le (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u)
    (h : Levels S P d w) (hn : S.Nonempty) : d ≤ 2*D.d := by
  obtain ⟨u,hu⟩ := hn
  have hs : children S atWit Step.c (atWit u) ⊆ D.N u.q.v ∩ D.N u.q.z := by
    intro c hh
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
    obtain ⟨ht,ht'⟩ := FinCount.mem.mp hv
    have hz : (v.c,v.q.z) ∈ L v.q.v v.i := ha _ ht none
    rw [← (Prod.mk.inj ht').1]
    exact mem_inter.mpr ⟨hc.point _ _ _ _ hz,(on_short _ (hc.line _ _ _ _ hz)).2.1⟩
  exact (h.choices _ hu).2.trans (Nat.mul_le_mul_left _
    ((card_le_card hs).trans (D.width_sel _ _ (hc.chosen _ _ _ _ (ha _ hu none)))))

omit [Fintype W] in
theorem coord_inj : Function.Injective (coords (W:=W)) := by
  rintro ⟨v,z,a,b⟩ ⟨v',z',a',b'⟩ he
  simp only [coords,Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
  rfl

omit [Fintype W] in
theorem determine {u v : Step W} (hm : mark u=mark v) (hp : pairArg u=pairArg v) :
    atWit u=atWit v ∧ (u.c=v.c → u=v) := by
  rcases u with ⟨⟨_,_,_,_⟩,_,_,_,_⟩
  rcases v with ⟨⟨_,_,_,_⟩,_,_,_,_⟩
  simp only [mark,frame,pairArg,Prod.mk.injEq] at hm hp
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hm
  obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := hp
  exact ⟨rfl,by rintro rfl;rfl⟩

theorem first_limit (hc : Cyclic D Γ L B g) (ha : ∀ u ∈ S, Action L u)
    (h : Levels S P d w) : S.card ≤ (marks D).card*(B^2*d) := by
  apply FinCount.upper (f:=mark) (fun _ hu => in_mark hc (ha _ hu))
  rintro ⟨⟨v,z⟩,i⟩ _
  let A := L v i
  have hm : (A ×ˢ A).card ≤ B^2 := by
    rw [card_product,sq]; exact Nat.mul_le_mul (hc.budget _ _) (hc.budget _ _)
  apply le_trans _ (Nat.mul_le_mul_right _ hm)
  apply FinCount.upper (f:=pairArg)
  · intro u hu
    obtain ⟨ht,he⟩ := FinCount.mem.mp hu
    simp only [mark,frame,Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    exact mem_product.mpr ⟨ha _ ht (some false),ha _ ht (some true)⟩
  · intro p _
    let T := FinCount.slice (FinCount.slice S mark ((v,z),i)) pairArg p
    rcases T.eq_empty_or_nonempty with he|⟨u,hu⟩
    · rw [show FinCount.slice _ _ _ = ∅ from he,card_empty]
      exact Nat.zero_le _
    have hj {v : Step W} (hv : v ∈ T) : atWit v=atWit u ∧ (v.c=u.c → v=u) := by
      obtain ⟨h₁,h₂⟩ := FinCount.mem.mp hv
      obtain ⟨h₃,h₄⟩ := FinCount.mem.mp hu
      exact determine ((FinCount.mem.mp h₁).2.trans (FinCount.mem.mp h₃).2.symm) (h₂.trans h₄.symm)
    apply le_trans _ (h.choices.upper (atWit u))
    apply card_le_card_of_injOn Step.c
    · intro v hv
      exact mem_image.mpr ⟨v,FinCount.mem.mpr ⟨(FinCount.mem.mp (FinCount.mem.mp hv).1).1,
        (hj hv).1⟩,rfl⟩
    · intro a ha b hb he
      obtain ⟨h₁,h₂⟩ := FinCount.mem.mp ha
      obtain ⟨h₃,h₄⟩ := FinCount.mem.mp hb
      exact (determine ((FinCount.mem.mp h₁).2.trans (FinCount.mem.mp h₃).2.symm)
        (h₂.trans h₄.symm)).2 he

end Turaudit.Steps
