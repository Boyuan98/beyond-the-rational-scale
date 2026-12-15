import KWZ.NetMark

/-! # Extracting a long path in the direction required by its short completion -/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition KWZ.Walk
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {c : X → Bool}
  {p : ℕ} {v : Fin (p+1) → X × X} {e : Fin p → Joint X}

structure Trail (G : SimpleGraph X) (c : X → Bool) (v : Fin (p+1) → X × X)
    (e : Fin p → Joint X) : Prop where
  link : ∀ i, Link G c (v i.castSucc) (v i.succ) (e i)
  vv : ∀ i j, i ≠ j → Disjoint (resident (v i)) (resident (v j))
  ve : ∀ i j, Disjoint (resident (v i)) (packet G (e j))
  ee : ∀ i j, i ≠ j → Disjoint (packet G (e i)) (packet G (e j))

lemma Trail.reversed (h : Trail G c v e) :
    Trail G c (fun i => v i.rev) (fun j => e j.rev) := by
  constructor
  · intro i
    rw [Fin.rev_castSucc,Fin.rev_succ]
    exact (h.link i.rev).flip
  · exact fun i j hij => h.vv _ _ (fun he => hij (Fin.rev_inj.mp he))
  · exact fun i j => h.ve _ _
  · exact fun i j hij => h.ee _ _ (fun he => hij (Fin.rev_inj.mp he))

structure Replace (G : SimpleGraph X) (c : X → Bool) (a : Joint X)
    (v : Fin (p+1) → X × X) (e : Fin p → Joint X) : Prop extends Trail G c v e where
  retained : keep G c a
  start : v 0 = corner G a 0
  finish : v (Fin.last p) = corner G a 1

lemma trail_of_cycle (h : Cycle (bridge G c) resident (packet G) (p+1)) :
    ∃ (a : Joint X) (v : Fin (p+1) → X × X) (e : Fin p → Joint X), Replace G c a v e := by
  obtain ⟨f,hsep,hlink,hw⟩ := h
  let v := fun i => (f i).1
  let e := fun i : Fin p => (f i.castSucc).2.2
  let a := (f (Fin.last p)).2.2
  have hl (i : Fin p) : Link G c (v i.castSucc) (v i.succ) (e i) := by
    have ht := Link.of_bridge (hw i.castSucc)
    rw [hlink i.castSucc i.succ (.inl rfl)] at ht
    exact ht
  have hr : Link G c (v (Fin.last p)) (v 0) a := by
    have ht := Link.of_bridge (hw (Fin.last p))
    rw [hlink (Fin.last p) 0 (.inr ⟨rfl,rfl⟩)] at ht
    exact ht
  have hh : Trail G c v e := by
    refine ⟨hl,?_,?_,?_⟩
    · intro i j hn
      rw [disjoint_left]
      exact fun x hi hj => hn (hsep i j x (.inl hi) (.inl hj))
    · intro i j
      rw [disjoint_left]
      intro x hi hj
      have he := hsep i j.castSucc x (.inl hi) (.inr hj)
      subst i
      exact disjoint_left.mp (hl j).disjoint hi hj
    · intro i j hn
      rw [disjoint_left]
      intro x hi hj
      have he := hsep i.castSucc j.castSucc x (.inr hi) (.inr hj)
      exact hn (Fin.castSucc_injective _ he)
  rcases hr.2 with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact ⟨a,_,_,hh.reversed,hr.1,by rw [Fin.rev_zero];exact hx,by rw [Fin.rev_last];exact hy⟩
  · exact ⟨a,v,e,hh,hr.1,hy,hx⟩

end
end KWZ.Short
