module

public import Exact.CutFans

/-! The two full tables with their root on a prescribed shore, keeping the original numerical budgets. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Exact
open SimpleGraph Finset Boards Pairing Low FinCount
open scoped Classical


set_option exponentiation.threshold 50000
namespace Shore
variable {W : Type} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}
    {s : UnitScale} {X : W → Prop}

theorem pencil_exists (hd : ∀ x, G.degree x ≤ D) (hn : 0 < (cutNeat G q X).card) :
    ∃ P : Pencil G q, X P.v ∧ (cutNeat G q X).card ≤ Fintype.card W * D^3 * P.J.card := by
  obtain ⟨r,hr⟩ := card_pos.mp hn
  let F := (frames G).filter fun p => X p.1
  have hf : ∀ f∈cutNeat G q X, axes f ∈ F := fun _ h =>
    mem_filter.mpr ⟨frame_mem (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  obtain ⟨p,hp₀,hp⟩ := FinCount.average hf ⟨axes r,hf r hr⟩
  let R := slice (neat G q) axes p
  let J := R.image endpoint
  have he : ∀ j ∈ J, ∃ z ∈ R, endpoint z=j := fun _ h => mem_image.mp h
  have : Nonempty (Fan W) := ⟨r⟩
  choose! z hz hj using he
  let P : Pencil G q :=
    { v := p.1
      axis := p.2
      J := J
      atLine := fun j i => ((z j).2 i).2
      arm := fun j h i => by
        have ha := fixed_arm (hz j h) i
        rwa [hj j h] at ha
      proper := fun j h => (mem_filter.mp (FinCount.mem.mp (hz j h)).1).2 }
  have hs : slice (cutNeat G q X) axes p ⊆ R := by
    intro f h
    obtain ⟨h₀,hp⟩ := FinCount.mem.mp h
    exact FinCount.mem.mpr ⟨(mem_filter.mp h₀).1,hp⟩
  refine ⟨P,(mem_filter.mp hp₀).2,hp.trans (Nat.mul_le_mul
    ((card_le_card (filter_subset _ _)).trans (frame_count hd)) ?_)⟩
  exact (card_le_card hs).trans (card_image_of_injOn (s:=R) (endpoint_inj p)).ge

theorem pencil (hx : SplitAt G X) (h : Data s G q) :
    ∃ P : Pencil G q, X P.v ∧ s.M 2 1918 ≤ P.J.card := by
  obtain ⟨P,hx₀,hP⟩ := pencil_exists h.upper ((s.pos _ _).trans_le (neat_lower hx h))
  refine ⟨P,hx₀,s.cancel 5 5030 ?_⟩
  rw [s.mul]
  apply ((neat_lower hx h).trans hP).trans
  apply Nat.mul_le_mul_right
  refine (Nat.mul_le_mul_right _ h.vertices).trans ?_
  rw [s.pow,s.mul]

theorem four_axes (hx : SplitAt G X) (h : Data s G q) :
    ∃ (P : Pencil G q) (B : Fourth P), X P.v ∧ s.M 2 1809 ≤ B.pool.card := by
  obtain ⟨P,hx₀,hp⟩ := pencil hx h
  obtain ⟨B,hb⟩ := P.fourth (card_pos.mp ((s.pos _ _).trans_le hp))
  refine ⟨P,B,hx₀,s.cancel 2 2012 ?_⟩
  rw [s.mul]
  exact ((h.meeting_lower hp).trans hb).trans
    (Nat.mul_le_mul_right _ ((card_le_univ P.J).trans h.vertices))

theorem tables (hx : SplitAt G X) (h : Data s G q) : ∃ T : Tables s G q, X T.P.v := by
  obtain ⟨P,B,hx₀,hb⟩ := four_axes hx h
  obtain ⟨X,hx,⟨S⟩⟩ := h.split hb
  have hu (i : Bool) : (S.table i).left.card ≤ s.M 1 1006 :=
    (G.card_neighborFinset_eq_degree _).le.trans (h.upper _)
  obtain ⟨Y,hy,hy',h₁⟩ :=
    s.four 596 (hu false) (fun _ he => S.degree false he) hx
  obtain ⟨V,hv,hv',h₂⟩ :=
    s.four 390 (hu true) (fun _ he => S.degree true (hy he)) hy'
  refine ⟨⟨P,B,X,S,V,hv.trans hy,hv',?_⟩,hx₀⟩
  intro i x fx y fy
  cases i
  · exact h₁ x (hv fx) y (hv fy)
  · exact (h₂ x fx y fy).trans (card_le_card (Latin.expand hy _ _))

end Shore
end Turaudit.Exact
