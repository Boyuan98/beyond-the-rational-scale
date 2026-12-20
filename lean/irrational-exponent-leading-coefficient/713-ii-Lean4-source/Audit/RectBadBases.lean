module

public import Audit.RectBadRows

/-! Fix one blocking set before any base choices. Counting equal or blocked bases uses the same injection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W U V : Type*} [Fintype W] {J : Reln W} {A K H D : ℕ}
  {M : Glue.Block U V} {G : SimpleGraph W} {T : Finset (Record W)}

def stops (M : Glue.Block U V) (G : SimpleGraph W) (K : ℕ) (e : Low.Move W) :=
  if h : ¬Glue.Available M G K (Low.ends e) then (Pairing.not_available.mp h).choose else ∅

omit [Fintype W] in
theorem hits {e : Low.Move W} (h : ¬Glue.Available M G K (Low.ends e)) :
    Pairing.Stops M G K (Low.ends e) (stops M G K e) := by
  rw [stops,dite_eq_left h]
  exact (Pairing.not_available.mp h).choose_spec

omit [Fintype W] in
theorem stops_small (e : Low.Move W) : (stops M G K e).card ≤ K := by
  by_cases h : ¬Glue.Available M G K (Low.ends e)
  · exact (hits h).size
  · simp [stops,h]

def spoil (M : Glue.Block U V) (G : SimpleGraph W) (K : ℕ) (t : Record W) (a : Option Bool) :=
  t.2 a ∈ stops M G K t.1 ∨ ∃ u, a ≠ u ∧ t.2 a = t.2 u

def stars (J : Reln W) := (Low.moves W).filter fun e =>
  ∀ a, J (Low.point e a) e.w

theorem stars_bound (hH : ∀ i, deg (rev J) i ≤ H) :
    (stars J).card ≤ order (rev J)*H^3 := by
  apply FinCount.upper (f:=Low.Step.w)
  · intro e he
    exact col J ((mem_filter.mp he).2 none)
  intro i _
  apply le_trans _ (Nat.pow_le_pow_left (hH i) _)
  rw [deg,show ∀ d : ℕ, d^3=d*(d*d) by intro;ring,← card_product,← card_product]
  apply card_le_card_of_injOn (fun e => (e.z,e.r false,e.r true))
  · intro e he
    obtain ⟨hs,hw⟩ := FinCount.mem.mp he
    have h := (mem_filter.mp hs).2
    rw [← hw]
    exact mem_product.mpr ⟨(in_nb _).mpr (h none),
      mem_product.mpr ⟨(in_nb _).mpr (h (some false)),(in_nb _).mpr (h (some true))⟩⟩
  · intro e he f hf hu
    obtain ⟨hz,hr⟩ := Prod.mk.inj hu
    obtain ⟨hx,hy⟩ := Prod.mk.inj hr
    exact Low.move_eq (a:=none) (b:=some false) (c:=some true)
      ((FinCount.mem.mp he).2.trans (FinCount.mem.mp hf).2.symm) hz hx hy (by decide)

theorem bad_base (hH : ∀ i, deg (rev J) i ≤ H) (hD : ∀ x, deg J x ≤ D)
    (a : Option Bool) (hT : ∀ t ∈ T, t ∈ records M G K J A ∧ spoil M G K t a) :
    T.card ≤ (order (rev J)*H^3)*(D^2*(K+2)) := by
  obtain ⟨b,c,hc⟩ := Low.rest a
  apply le_trans _ (Nat.mul_le_mul_right _ (stars_bound hH))
  apply FinCount.upper (f:=Prod.fst)
  · intro t ht
    exact mem_filter.mpr ⟨Low.move_mem _,fun j => (incidence (hT t ht).1 j).2.1⟩
  intro e _
  let U' := nb J (Low.point e b) ×ˢ nb J (Low.point e c)
  let blocked (p : W × W) := insert p.1 (insert p.2 (stops M G K e))
  have hl : (Pairing.choices U' blocked).card ≤ D^2*(K+2) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (show U'.card ≤ D^2 by
      unfold U'; rw [card_product,sq]; exact Nat.mul_le_mul (hD _) (hD _)))
    apply Pairing.choices_le
    intro p _
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (stops_small _))))
  apply le_trans _ hl
  apply card_le_card_of_injOn (fun t => ((t.2 b,t.2 c),t.2 a))
  · intro t ht
    obtain ⟨hs,he⟩ := FinCount.mem.mp ht
    obtain ⟨h,hu⟩ := hT _ hs
    subst e
    refine Pairing.mem_choices.mpr ⟨mem_product.mpr ⟨(in_nb _).mpr (incidence h b).2.2,
      (in_nb _).mpr (incidence h c).2.2⟩,?_⟩
    simp only [blocked,mem_insert]
    rcases hu with ha|⟨u,hau,he⟩
    · exact Or.inr (Or.inr ha)
    · rcases hc u with rfl|rfl|rfl
      · exact (hau rfl).elim
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
  · intro t ht u hu he
    obtain ⟨hp,ha⟩ := Prod.mk.inj he
    obtain ⟨hb,hd⟩ := Prod.mk.inj hp
    apply Prod.ext ((FinCount.mem.mp ht).2.trans (FinCount.mem.mp hu).2.symm)
    funext j
    rcases hc j with rfl|rfl|rfl <;> assumption

end Turaudit.Rect
