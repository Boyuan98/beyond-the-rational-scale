import KWZ.Trail

/-! # Injectivity after replacing the marked first step -/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition
open KWZ.Fixed (Site)
open KWZ.Family (Active)
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] {G : SimpleGraph X} {c : X → Bool}
  {p : ℕ} {v : Fin (p+1) → X × X} {e : Fin p → Joint X} {a : Joint X}

lemma kinds (s : Site) (hs : s ≠ .extra false) :
    (∃ r, s = .point r) ∨ (∃ t, s = icon t) := by
  cases s with
  | point r => exact .inl ⟨r,rfl⟩
  | extra b =>
    cases b
    · contradiction
    · exact .inr ⟨none,rfl⟩
  | proofAt r b => exact .inr ⟨some (r,b),rfl⟩

def node (G : SimpleGraph X) (v : Fin (p+1) → X × X) (e : Fin p → Joint X)
    (i : Fin p) : Site → X
  | .point r => pick (v i.castSucc) r
  | .extra _ => bead G (e i) none
  | .proofAt r b => bead G (e i) (some (r,b))

lemma node_icon (G : SimpleGraph X) (v : Fin (p+1) → X × X) (e : Fin p → Joint X)
    (i : Fin p) (t : Token) : node G v e i (icon t) = bead G (e i) t := by
  rcases t with _|⟨r,b⟩ <;> rfl

lemma Trail.node_unique (h : Trail G c v e) {i j : Fin p} {s t : Site}
    (hs : s ≠ .extra false) (ht : t ≠ .extra false)
    (he : node G v e i s = node G v e j t) : i = j ∧ s = t := by
  rcases kinds s hs with ⟨r,rfl⟩|⟨r,rfl⟩ <;> rcases kinds t ht with ⟨b,rfl⟩|⟨b,rfl⟩
  · rw [node,node] at he
    have hx : i = j := by
      by_contra hij
      have hn := h.vv i.castSucc j.castSucc (fun he => hij (Fin.castSucc_injective _ he))
      exact disjoint_left.mp hn (pick_mem _ r) (he.symm ▸ pick_mem _ b)
    subst j
    exact ⟨rfl,congrArg Site.point ((h.link i).inj he)⟩
  · rw [node_icon,node] at he
    exact False.elim (disjoint_left.mp (h.ve i.castSucc j)
      (pick_mem _ r) (he.symm ▸ bead_mem G (e j) b))
  · rw [node_icon,node] at he
    exact False.elim (disjoint_left.mp (h.ve j.castSucc i)
      (pick_mem _ b) (he ▸ bead_mem G (e i) r))
  · rw [node_icon,node_icon] at he
    have hx : i = j := by
      by_contra hij
      exact disjoint_left.mp (h.ee _ _ hij) (bead_mem G (e i) r)
        (he.symm ▸ bead_mem G (e j) b)
    subst j
    exact ⟨rfl,congrArg icon ((h.link i).1.1.bead_inj he)⟩

lemma Trail.node_color (h : Trail G c v e) (i : Fin p) (s : Site) :
    c (node G v e i s) = true := by
  cases s with
  | point r => exact (h.link i).color r
  | extra _ => exact (h.link i).1.light none
  | proofAt r b => exact (h.link i).1.light (some (r,b))

lemma Replace.no_cross (h : Replace G c a v e) {i : Fin p} {j : Ix} {s t : Site}
    (hs : s ≠ .extra false) (hj : j ≠ 0) (ht : Active j t) :
    node G v e i s ≠ picture G a j t := by
  intro he
  have hv := h.toTrail.node_color i s
  rw [he] at hv
  obtain ⟨rfl,r,rfl⟩ := h.retained.no_tail hj ht hv
  rw [← pick_picture,← h.finish] at he
  rcases kinds s hs with ⟨b,rfl⟩|⟨b,rfl⟩
  · rw [node] at he
    exact disjoint_left.mp (h.vv i.castSucc (Fin.last p) (Fin.castSucc_ne_last i))
      (pick_mem _ b) (he.symm ▸ pick_mem _ r)
  · rw [node_icon] at he
    exact disjoint_left.mp (h.ve (Fin.last p) i)
      (pick_mem _ r) (he ▸ bead_mem G (e i) b)

end
end KWZ.Short
