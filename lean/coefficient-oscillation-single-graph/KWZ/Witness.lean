import KWZ.Pairs

/-! # Choosing the 232 distinct witnesses greedily -/
namespace KWZ.Codegree
open SimpleGraph Finset Fixed
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] {G : SimpleGraph X}

abbrev Triple (X : Type*) := X × X × X

def sees (G : SimpleGraph X) (v : X) (t : Triple X) :=
  G.Adj v t.1 ∧ G.Adj v t.2.1 ∧ G.Adj v t.2.2

def deficit (G : SimpleGraph X) (t : Triple X) := num (fun v => sees G v t) < 407

def request (f : Point → X) (w : Witness) : Triple X :=
  (f (left w.1 w.2.1), f (right w.1 w.2.1), f (label w.1 w.2.1))

lemma fill_witness (f : Point → X) (h : ∀ w, ¬ deficit G (request f w)) (S : Finset Witness) :
    ∃ g : Witness → X, Set.InjOn g (↑S) ∧
      ∀ w ∈ S, g w ∉ univ.image f ∧ sees G (g w) (request f w) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => f (close false),by simp⟩
  | @insert w S hw ih =>
    obtain ⟨g,hi,hg⟩ := ih
    let t := univ.filter (fun v => sees G v (request f w))
    have ht : 407 ≤ #t := by
      have hx := le_of_not_gt (show num (fun v => sees G v (request f w)) < 407 → False from h w)
      rw [num_eq] at hx
      exact_mod_cast hx
    have hu : #(univ.image f ∪ S.image g) < #t := by
      apply lt_of_le_of_lt (card_union_le _ _)
      apply lt_of_le_of_lt (Nat.add_le_add card_image_le card_image_le)
      rw [card_univ,card_point]
      have hs := card_lt_univ_of_notMem hw
      rw [card_witness] at hs
      omega
    obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card hu
    rw [mem_union,not_or] at hv'
    have hn (u : Witness) (h' : u ∈ S) : g u ≠ v := fun he =>
      hv'.2 (mem_image.mpr ⟨u,h',he⟩)
    refine ⟨Function.update g w v,?_,?_⟩
    · intro a ha b hb hab
      rw [Finset.mem_coe,mem_insert] at ha hb
      rcases ha with rfl|ha
      · rcases hb with rfl|hb
        · rfl
        · have hb' : b ≠ a := fun he => hw (he ▸ hb)
          simp only [Function.update_self,Function.update_of_ne hb'] at hab
          exact False.elim (hn b hb hab.symm)
      · have ha' : a ≠ w := fun he => hw (he ▸ ha)
        rcases hb with rfl|hb
        · simp only [Function.update_self,Function.update_of_ne ha'] at hab
          exact False.elim (hn a ha hab)
        · have hb' : b ≠ w := fun he => hw (he ▸ hb)
          rw [Function.update_of_ne ha',Function.update_of_ne hb'] at hab
          exact hi ha hb hab
    · intro a ha
      rw [mem_insert] at ha
      rcases ha with ha|ha
      · subst a
        rw [Function.update_self]
        exact ⟨hv'.1,(mem_filter.mp hv).2⟩
      · have ha' : a ≠ w := fun he => hw (he ▸ ha)
        rw [Function.update_of_ne ha']
        exact hg a ha

private lemma fill_all (f : Point → X) (h : ∀ w, ¬ deficit G (request f w)) :
    ∃ g : Witness → X, Set.InjOn g Set.univ ∧
      ∀ w, g w ∉ univ.image f ∧ sees G (g w) (request f w) := by
  simpa only [Finset.coe_univ, Finset.mem_univ, forall_true_left]
    using fill_witness f h univ

theorem has_deficit (hg : H.Free G) (f : Point → X) (hf : Function.Injective f) :
    ∃ w : Witness, deficit G (request f w) := by
  by_contra! hn
  obtain ⟨g,hi,hg'⟩ := fill_all f hn
  have miss (p : Point) (w : Witness) : f p ≠ g w := fun h =>
    (hg' w).1 (mem_image.mpr ⟨p,mem_univ p,h⟩)
  let F : Vertex → X := Sum.elim f g
  have inj : Function.Injective F := by
    rintro (p|w) (q|v) he
    · exact congrArg Sum.inl (hf he)
    · exact False.elim (miss p v he)
    · exact False.elim (miss q w he.symm)
    · exact congrArg Sum.inr (hi (Set.mem_univ w) (Set.mem_univ v) he)
  have adj (p : Point) (w : Witness) (h : belongs p w) : G.Adj (f p) (g w) := by
    have hs := (hg' w).2
    rcases h with h|h|h <;> subst p
    · exact hs.1.symm
    · exact hs.2.1.symm
    · exact hs.2.2.symm
  apply hg
  refine ⟨⟨⟨F,?_⟩,inj⟩⟩
  rintro (p|w) (q|v) h
  · exact False.elim h
  · exact adj _ _ h
  · exact (adj _ _ h).symm
  · exact False.elim h

end
end KWZ.Codegree
