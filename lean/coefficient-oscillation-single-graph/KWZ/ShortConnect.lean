import KWZ.ShortReseed

/-! # Passing from honest cycles to the deterministic permutation test -/
namespace KWZ.Short
open SimpleGraph Extract Finset Uniform Stability Equiv
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {ω : RingData X} {ε : ℝ}

abbrev Inner (X : Type) := Fin 1 → X
def innerWord (T : X → Perm X) (b : Inner X) : Perm X :=
  (List.ofFn (fun i : Fin 1 => T (b i))).foldl (fun p q => q*p) 1

def steady (G : SimpleGraph X) (ω : RingData X) :=
  ∀ i, covered G (ω.1 i,ω.1 (rot i))

theorem Ready.unsteady [Nonempty X] (h : Ready G ε) :
    rate (fun ω => ¬ steady G ω) ≤ 107544*ε := by
  have hx := ring_any (fun p => ¬ covered G p)
  apply le_trans _ (hx.trans _)
  · apply rate_le
    intro ω hω
    exact not_forall.mp hω
  · linarith only [h.holes]

omit [Fintype X] in
lemma walk {n : ℕ} (R : Fin n → Perm X) (v : Fin (n+1) → X) (acc : Perm X) (x : X)
    (h : ∀ i, R i (v i.castSucc) = v i.succ) (ha : acc x = v 0) :
    ((List.ofFn R).foldl (fun p q => q*p) acc) x = v (Fin.last n) := by
  induction n generalizing acc with
  | zero => simpa using ha
  | succ n ih =>
    rw [List.ofFn_succ,List.foldl_cons]
    apply ih (fun i => R i.succ) (fun i => v i.succ) (R 0 * acc)
    · exact fun i => h i.succ
    · change R 0 (acc x) = v (Fin.succ 0)
      rw [ha]
      exact h 0

def splitWord (X : Type) : Word X ≃ X × X × Inner X :=
  (Fin.snocEquiv (fun _ : Fin 3 => X)).symm.trans
    (Equiv.prodCongr (Equiv.refl X) (Fin.consEquiv (fun _ : Fin 2 => X)).symm)

def action (G : SimpleGraph X) (w : Word X) : Perm X :=
  rows G (splitWord X w).1 * innerWord (rows G) (splitWord X w).2.2 *
    rows G (splitWord X w).2.1

lemma advance {w : Word X} {s : Seed X} (h : Success G (run G (w,s)))
    (hc : steady G (run G (w,s))) (i : Step) :
    rows G (w i) ((run G (w,s)).1 i.castSucc) = (run G (w,s)).1 i.succ := by
  have he := hc i.castSucc
  rw [rot_cast] at he
  rw [← show labelAt G (run G (w,s)) i.castSucc = w i from h.inputs i]
  exact (covered_value he (h.step i)).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma endpoint {w : Word X} {s : Seed X} (h : Success G (run G (w,s)))
    (hc : steady G (run G (w,s))) :
    action G w s.1 = (run G (w,s)).1 last := by
  have hp : rows G (w 0) s.1 = (run G (w,s)).1 (Fin.succ (0 : Step)) := by
    have hx := advance h hc 0
    change rows G (w 0) ((run G (w,s)).1 0) = _ at hx
    rw [h.from_start] at hx
    exact hx
  have hw : innerWord (rows G) (splitWord X w).2.2 (rows G (w 0) s.1) =
      (run G (w,s)).1 (Fin.castSucc (Fin.last 2)) :=
    walk (fun i : Fin 1 => rows G (w i.succ.castSucc))
      (fun i : Fin 2 => (run G (w,s)).1 i.succ.castSucc) 1 (rows G (w 0) s.1)
      (fun i => advance h hc i.succ.castSucc) hp
  change rows G (w (Fin.last 2))
    (innerWord (rows G) (splitWord X w).2.2 (rows G (w 0) s.1)) = _
  rw [hw]
  exact advance h hc (Fin.last 2)

lemma closing {w : Word X} {s : Seed X} (h : Success G (run G (w,s)))
    (hc : steady G (run G (w,s))) :
    rows G s.1 (action G w s.1) = labelAt G (run G (w,s)) last ∧
    rows G (labelAt G (run G (w,s)) last) s.1 = action G w s.1 := by
  have he := hc last
  rw [rot_last] at he
  obtain ⟨h₁,h₂⟩ := covered_value he h.final
  have h₀ : (run G (w,s)).1 0 = s.1 := h.from_start
  have hs : rows G ((run G (w,s)).1 last) ((run G (w,s)).1 0) =
      rows G ((run G (w,s)).1 0) ((run G (w,s)).1 last) := covered_symm he
  rw [h₀] at h₁ h₂ hs
  rw [endpoint h hc]
  refine ⟨hs.symm.trans h₁,?_⟩
  exact (congrArg (rows G _) h₂.symm).trans (rows_invol _ _ _)

abbrev Test (X : Type) := Inner X × (X × X) × (X × X)

def arrange (X : Type) : Joint X ≃ Test X × Keys × Keys where
  toFun a := (((splitWord X a.1).2.2, ((splitWord X a.1).1,(splitWord X a.1).2.1),
    (a.2.1.1,a.2.2.1)),a.2.1.2,a.2.2.2)
  invFun t := ((splitWord X).symm (t.1.2.1.1,t.1.2.1.2,t.1.1),
    (t.1.2.2.1,t.2.1),(t.1.2.2.2,t.2.2))
  left_inv t := by simp
  right_inv t := by simp

lemma pass {a : Joint X} (h : Agree G a)
    (hl : steady G (fromLeft G a)) (hr : steady G (fromRight G a)) :
    experiment (rows G) (innerWord (rows G)) (arrange X a).1 := by
  obtain ⟨hs,ht,he⟩ := h
  apply rowPair_of_closing (closing hs hl).1
  rw [show labelAt G (run G (a.1,a.2.1)) last = labelAt G (run G (a.1,a.2.2)) last from he]
  exact (closing ht hr).2

theorem Ready.test [Nonempty X] (h : Ready G ε) :
    rate (fun t => ¬experiment (rows G) (innerWord (rows G)) t) ≤ 220000*ε := by
  rw [← rate_fst (Y := Keys × Keys),← rate_equiv (arrange X)]
  let l := fun a => ¬steady G (fromLeft G a)
  let r := fun a => ¬steady G (fromRight G a)
  have hl : rate l ≤ 107544*ε :=
    (left_rate G (fun ω => ¬steady G ω)).le.trans h.unsteady
  have hr : rate r ≤ 107544*ε :=
    (right_rate G (fun ω => ¬steady G ω)).le.trans h.unsteady
  apply le_trans _ ((rate_or (fun a => ¬Agree G a) (fun a => l a ∨ r a)).trans _)
  · apply rate_le
    intro a hn
    by_contra! hx
    exact hn (pass hx.1 (not_not.mp hx.2.1) (not_not.mp hx.2.2))
  · linarith only [rate_or l r,h.disagree,hl,hr,h.pos]

end
end KWZ.Short
