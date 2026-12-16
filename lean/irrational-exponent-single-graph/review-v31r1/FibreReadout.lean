module
public import Audit.StepSurvey

/-!
Additional checks for §§14.2–14.4.  This file is downstream of the
verified v31 project.  No change to the main theorem or its proof.

Fix a pole q, a common column c and two ordered witnesses i,j.
Use the actual step set after colouring and after any further cuts.
Even if the (x,y)-completions depend on c, their two cardinalities
multiply exactly in the unpruned panel. After validity filtering the
corresponding assertion is only an upper bound.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Review
open Finset Steps Pairing High
open scoped Classical
variable {W : Type*} {S U : Finset (Step W)} {q : Colour.Tuple W W} {i j c : W}
    {P d w : ℕ}

def completions (S : Finset (Step W)) (q : Colour.Tuple W W) (i c : W) :=
  FinCount.slice S atChoice ((q,i),c)

def fixed (T : Finset (Edge W W)) (q : Colour.Tuple W W) (i j c : W) :=
  FinCount.slice (High.panel T q) revTrip (i,j,c)

theorem same_key {a b : Step W}
    (ha : a ∈ completions S q i c) (hb : b ∈ completions S q j c) :
    commonKey a = commonKey b := by
  have hh₁ : (a.q=q ∧ a.i=i) ∧ a.c=c := by
    simpa only [atChoice,atWit,Prod.mk.injEq] using (FinCount.mem.mp ha).2
  have hh₂ : (b.q=q ∧ b.i=j) ∧ b.c=c := by
    simpa only [atChoice,atWit,Prod.mk.injEq] using (FinCount.mem.mp hb).2
  obtain ⟨⟨h₁,_⟩,h₂⟩ := hh₁
  obtain ⟨⟨h₃,_⟩,h₄⟩ := hh₂
  exact Prod.ext (h₁.trans h₃.symm) (h₂.trans h₄.symm)

theorem fixed_image (S : Finset (Step W)) (q : Colour.Tuple W W) (i j c : W) :
    fixed (raw S) q i j c =
      ((completions S q i c) ×ˢ (completions S q j c)).image link := by
  ext e
  constructor
  · intro he
    obtain ⟨h,htr⟩ := FinCount.mem.mp he
    obtain ⟨hr,hq⟩ := FinCount.mem.mp h
    have hn : e.wit false=i ∧ e.wit true=j ∧ e.c=c := by
      simpa only [revTrip,Prod.mk.injEq] using htr
    exact mem_image.mpr ⟨(part e false,part e true),mem_product.mpr
      ⟨FinCount.mem.mpr ⟨mem_raw.mp hr false,Prod.ext (Prod.ext hq hn.1) hn.2.2⟩,
       FinCount.mem.mpr ⟨mem_raw.mp hr true,Prod.ext (Prod.ext hq hn.2.1) hn.2.2⟩⟩,
       link_read e⟩
  · intro he
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp h
    have hr : link (a,b) ∈ raw S := mem_image.mpr ⟨(a,b),
      FinCount.twins_mem.mpr ⟨⟨(FinCount.mem.mp ha).1,(FinCount.mem.mp hb).1⟩,same_key ha hb⟩,rfl⟩
    have ha' : (a.q=q ∧ a.i=i) ∧ a.c=c := by
      simpa only [atChoice,atWit,Prod.mk.injEq] using (FinCount.mem.mp ha).2
    have hb' : (b.q=q ∧ b.i=j) ∧ b.c=c := by
      simpa only [atChoice,atWit,Prod.mk.injEq] using (FinCount.mem.mp hb).2
    exact FinCount.mem.mpr ⟨FinCount.mem.mpr ⟨hr,ha'.1.1⟩,
      Prod.ext ha'.1.2 (Prod.ext hb'.1.2 ha'.2)⟩

theorem fixed_product (S : Finset (Step W)) (q : Colour.Tuple W W) (i j c : W) :
    (fixed (raw S) q i j c).card =
      (completions S q i c).card * (completions S q j c).card := by
  rw [fixed_image,← card_product]
  apply card_image_of_injOn
  rintro ⟨a,b⟩ h ⟨a',b'⟩ h' he
  exact inject_link (same_key (mem_product.mp h).1 (mem_product.mp h).2)
    (same_key (mem_product.mp h').1 (mem_product.mp h').2) he

theorem dyadic (h : Levels S P d w) (ha : (completions S q i c).Nonempty) :
    (completions S q i c).card ≤ w ∧ w ≤ 2 * (completions S q i c).card := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨ha,hq⟩ := FinCount.mem.mp ha
  unfold completions
  rw [← hq]
  exact weights h ha

theorem fixed_bounds (h : Levels S P d w)
    (hi : (completions S q i c).Nonempty) (hj : (completions S q j c).Nonempty) :
    w^2 ≤ 4*(fixed (raw S) q i j c).card ∧
    (fixed (raw S) q i j c).card ≤ w^2 := by
  have h₁ := dyadic h hi
  have h₂ := dyadic h hj
  rw [fixed_product,sq]
  refine ⟨(Nat.mul_le_mul h₁.2 h₂.2).trans ?_,Nat.mul_le_mul h₁.1 h₂.1⟩
  exact le_of_eq (by ring)

theorem whole_preserves (h : Whole S U atChoice)
    (hu : (completions U q i c).Nonempty) :
    completions U q i c = completions S q i c := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨ha,he⟩ := FinCount.mem.mp ha
  unfold completions
  rw [← he]
  exact h.slice ha

theorem coarser_preserves (h : Whole S U atWit)
    (hi : (completions U q i c).Nonempty) (hj : (completions U q j c).Nonempty) :
    fixed (raw U) q i j c = fixed (raw S) q i j c := by
  have h' : Whole S U atChoice := h.refine (fun _ _ he => (Prod.mk.inj he).1)
  rw [fixed_image,fixed_image,whole_preserves h' hi,whole_preserves h' hj]

theorem retained_upper (h : Levels S P d w) (q : Colour.Tuple W W) (i j c : W) :
    (fixed (retained S) q i j c).card ≤ w^2 :=
  Steps.weight h q (i,j,c)

/-- Diagonal pairs are forbidden by the subsequent validity filter. -/
theorem retained_diagonal (S : Finset (Step W)) (q : Colour.Tuple W W) (i c : W) :
    fixed (retained S) q i i c = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨h,htr⟩ := FinCount.mem.mp he
  have hv := (mem_filter.mp (FinCount.mem.mp h).1).2
  have hn : e.wit false=i ∧ e.wit true=i ∧ e.c=c := by
    simpa only [revTrip,Prod.mk.injEq] using htr
  exact hv.1 (hn.1.trans hn.2.1.symm)

/-- An explicit one-step counterexample to moving the product equality
through the validity filter. It makes no claim about graph hypotheses. -/
theorem diagonal_example :
    ∃ (S : Finset (Step Unit)) (q : Colour.Tuple Unit Unit),
      (fixed (raw S) q () () ()).card = 1 ∧ (fixed (retained S) q () () ()).card = 0 := by
  let q : Colour.Tuple Unit Unit := ⟨(),(),(),()⟩
  let a : Step Unit := ⟨q,(),(),(),()⟩
  refine ⟨{a},q,?_,?_⟩
  · rw [fixed_product]
    have he : completions {a} q () () = {a} := by
      ext x
      constructor
      · exact fun h => (FinCount.mem.mp h).1
      · intro h
        obtain rfl := mem_singleton.mp h
        exact FinCount.mem.mpr ⟨mem_singleton_self _,rfl⟩
    rw [he,card_singleton]
  · rw [retained_diagonal,card_empty]

/-- Redo the three refinements retaining the additional conclusion that
each final nonempty (q,i,c)-fibre is its entire original fibre. -/
theorem cuts (S : Finset (Step W)) :
    ∃ (U : Finset (Step W)) (P d w : ℕ), Whole S U atChoice ∧
      0 < P ∧ 0 < d ∧ 0 < w ∧ Levels U P d w ∧
      S.card ≤ (Rect.bins S.card)^3*U.card := by
  obtain ⟨S₁,w,h₁,hw,hwt,hc₁⟩ := Steps.classify S atChoice id
  obtain ⟨S₂,d,h₂,hd,hch,hc₂⟩ := Steps.classify S₁ atWit Step.c
  obtain ⟨S₃,P,h₃,hP,hpe,hc₃⟩ := Steps.classify S₂ Step.q Step.i
  have h₄ : Whole S₁ S₂ atChoice := h₂.refine (fun _ _ h => (Prod.mk.inj h).1)
  have h₅ : Whole S₂ S₃ atWit := h₃.refine (fun _ _ h => (Prod.mk.inj h).1)
  have h₆ : Whole S₂ S₃ atChoice := h₅.refine (fun _ _ h => (Prod.mk.inj h).1)
  have hall : Whole S S₃ atChoice := by
    refine ⟨h₃.sub.trans (h₂.sub.trans h₁.sub),?_⟩
    intro a ha b hb he
    have hs₁ := h₁.all a (h₂.sub (h₃.sub ha)) b hb he
    have hs₂ := h₄.all a (h₃.sub ha) b hs₁ he
    exact h₆.all a ha b hs₂ he
  refine ⟨S₃,P,d,w,hall,hP,hd,hw,⟨hpe,hch.restrict h₅,(hwt.restrict h₄).restrict h₆⟩,?_⟩
  have h₇ := bins_mono (card_le_card h₁.sub)
  have h₈ := bins_mono (card_le_card (h₂.sub.trans h₁.sub))
  calc
    _ ≤ Rect.bins S.card*S₁.card := hc₁
    _ ≤ Rect.bins S.card*(Rect.bins S₁.card*S₂.card) := Nat.mul_le_mul_left _ hc₂
    _ ≤ Rect.bins S.card*(Rect.bins S.card*(Rect.bins S.card*S₃.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h₇ (hc₃.trans (Nat.mul_le_mul_right _ h₈)))
    _ = _ := by ring

/-- A single simultaneous choice. No product hypothesis is imposed on S. -/
theorem certify (S : Finset (Step W)) :
    ∃ (U : Finset (Step W)) (P d w : ℕ), U ⊆ S ∧
      0 < P ∧ 0 < d ∧ 0 < w ∧ Levels U P d w ∧
      S.card ≤ (Rect.bins S.card)^3*U.card ∧
      ∀ (q : Colour.Tuple W W) (i j c : W),
        (fixed (retained U) q i j c).card ≤ w^2 ∧
        ((completions U q i c).Nonempty → (completions U q j c).Nonempty →
          fixed (raw U) q i j c = fixed (raw S) q i j c ∧
          (fixed (raw U) q i j c).card =
            (completions S q i c).card * (completions S q j c).card ∧
          w^2 ≤ 4*(fixed (raw U) q i j c).card ∧
          (fixed (raw U) q i j c).card ≤ w^2) := by
  obtain ⟨U,P,d,w,h,hP,hd,hw,hl,hm⟩ := cuts S
  refine ⟨U,P,d,w,h.sub,hP,hd,hw,hl,hm,?_⟩
  intro q i j c
  refine ⟨retained_upper hl q i j c,?_⟩
  intro hi hj
  have he : fixed (raw U) q i j c = fixed (raw S) q i j c := by
    rw [fixed_image,fixed_image,whole_preserves h hi,whole_preserves h hj]
  exact ⟨he, (congrArg Finset.card he).trans (fixed_product S q i j c), fixed_bounds hl hi hj⟩

/-- A shared first row precludes validity even when the witnesses differ. -/
theorem clash {x : W} (hi : ∀ a ∈ completions S q i c, a.x = x)
    (hj : ∀ b ∈ completions S q j c, b.x = x) :
    fixed (retained S) q i j c = ∅ := by
  apply eq_empty_of_forall_notMem
  intro e he
  obtain ⟨h,htr⟩ := FinCount.mem.mp he
  obtain ⟨hr,hq⟩ := FinCount.mem.mp h
  obtain ⟨hu,hv⟩ := mem_filter.mp hr
  have hn : e.wit false=i ∧ e.wit true=j ∧ e.c=c := by
    simpa only [revTrip,Prod.mk.injEq] using htr
  have hl := hi (part e false) (FinCount.mem.mpr
    ⟨mem_raw.mp hu false,Prod.ext (Prod.ext hq hn.1) hn.2.2⟩)
  have hr' := hj (part e true) (FinCount.mem.mpr
    ⟨mem_raw.mp hu true,Prod.ext (Prod.ext hq hn.2.1) hn.2.2⟩)
  exact hv.2.1 (hl.trans hr'.symm)

/-- Two steps with distinct ordered witnesses. Only their first rows agree
among the four row coordinates. This tests arbitrary step sets, not the
hypotheses of the host theorem or the asymptotic global retention estimate. -/
theorem off_diagonal_example :
    ∃ (S : Finset (Step (Fin 10))) (q : Colour.Tuple (Fin 10) (Fin 10)),
      S.card = 2 ∧ (4:Fin 10) ≠ 5 ∧
      (fixed (raw S) q 4 5 6).card = 1 ∧ (fixed (retained S) q 4 5 6).card = 0 := by
  let q : Colour.Tuple (Fin 10) (Fin 10) := ⟨0,1,2,3⟩
  let a : Step (Fin 10) := ⟨q,4,6,7,8⟩
  let b : Step (Fin 10) := ⟨q,5,6,7,9⟩
  have hd : (4:Fin 10) ≠ 5 := by decide
  have hab : a ≠ b := fun he => hd (congrArg Step.i he)
  have ha : completions {a,b} q 4 6 = {a} := by
    ext u
    simp only [completions,FinCount.mem,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,he⟩
      · rfl
      · exact False.elim (hd (congrArg (fun z => z.1.2) he).symm)
    · rintro rfl
      exact ⟨Or.inl rfl,rfl⟩
  have hb : completions {a,b} q 5 6 = {b} := by
    ext u
    simp only [completions,FinCount.mem,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|rfl,he⟩
      · exact False.elim (hd (congrArg (fun z => z.1.2) he))
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl,rfl⟩
  refine ⟨{a,b},q,by simp [hab],hd,?_,?_⟩
  · rw [fixed_product,ha,hb,card_singleton,card_singleton]
  · rw [clash (x:=7),card_empty]
    · intro z hz
      rw [ha] at hz
      exact congrArg Step.x (mem_singleton.mp hz)
    · intro z hz
      rw [hb] at hz
      exact congrArg Step.x (mem_singleton.mp hz)

end Turaudit.Review
