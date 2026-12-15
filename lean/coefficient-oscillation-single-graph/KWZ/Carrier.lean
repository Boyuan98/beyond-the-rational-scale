import KWZ.Packet

/-!
# Short rows as parallel edges
Each retained joint trial carries its own completion.
-/
namespace KWZ.Short
open SimpleGraph Finset Uniform Transition Extract
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {G : SimpleGraph X} {a : Joint X}
  {c : X → Bool} {u v : X × X}

def Link (G : SimpleGraph X) (c : X → Bool) (u v : X × X) (a : Joint X) :=
  keep G c a ∧ ((u = corner G a 0 ∧ v = corner G a 1) ∨
    (u = corner G a 1 ∧ v = corner G a 0))

lemma Link.flip (h : Link G c u v a) : Link G c v u a := by
  unfold Link at *
  tauto

lemma Link.nodup (h : Link G c u v a) : Disjoint (resident u) (resident v) := by
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.1.1.ends
  · exact h.1.1.ends.symm

lemma Link.disjoint (h : Link G c u v a) : Disjoint (resident u) (packet G a) := by
  rcases h.2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact h.1.1.end_packet _

lemma Link.inj (h : Link G c u v a) : Function.Injective (pick u) := by
  rcases h.2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact h.1.1.corner_inj _

lemma Link.color (h : Link G c u v a) (r : Bool) : c (pick u r) = true := by
  apply h.1.color
  rw [core,mem_union,mem_union]
  rcases h.2 with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact Or.inl (.inl (pick_mem _ _))
  · exact Or.inl (.inr (pick_mem _ _))

lemma keep.light (h : keep G c a) (t : Token) : c (bead G a t) = true :=
  h.color (mem_union_right _ (bead_mem _ _ _))

lemma Link.step (h : Link G c u v a) (r b : Bool) :
    G.Adj (pick u r) (bead G a (some (r,b))) ∧
    G.Adj (pick v r) (bead G a (some (r,b))) ∧
    G.Adj (bead G a none) (bead G a (some (r,b))) := by
  have ht := h.1.1.covers (.inl 0) r b
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [pick_picture,pick_picture]
  · exact ht
  · exact ⟨ht.2.1,ht.1,ht.2.2⟩

lemma spoiled.shared (h : spoiled G a) : bead G a none = a.1 0 :=
  h.1.2.1.1.inputs 0

lemma spoiled.first (h : spoiled G a) (r : Bool) :
    ∃ q, Entry G (pick (corner G a 0) r) (pick (corner G a 1) r) (a.1 0) q := by
  cases r
  · have hx := h.1.1.1.step 0
    rw [show labelAt G (fromLeft G a) (Fin.castSucc (0 : Step)) = a.1 0 from h.1.1.1.inputs 0] at hx
    exact ⟨_,hx⟩
  · have hx := h.1.2.1.1.step 0
    rw [show labelAt G (fromRight G a) (Fin.castSucc (0 : Step)) = a.1 0 from h.1.2.1.1.inputs 0] at hx
    exact ⟨_,hx⟩

def options (G : SimpleGraph X) (u : X × X) (x b : X) :=
  x = b ∨ possible G x u.1 b ∨ possible G x u.2 b

lemma Link.option (h : Link G c u v a) {x : X} (hx : x ∈ resident v ∨ x ∈ packet G a) :
    options G u x (a.1 0) := by
  rcases hx with hx|hx
  · obtain ⟨r,rfl⟩ := (mem_resident _ _).mp hx
    obtain ⟨q,hq⟩ := h.1.1.first r
    have he : Entry G (pick u r) (pick v r) (a.1 0) q := by
      rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hq
      · exact hq.swap
    have hh := he.turn.short_possible (Or.inl rfl)
    cases r
    · exact Or.inr (.inl hh)
    · exact Or.inr (.inr hh)
  · obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    rcases t with _|⟨r,b⟩
    · exact Or.inl h.1.1.shared
    · rw [← h.1.1.shared]
      exact Or.inr (.inl (.inl (h.step r b).2.2.symm))

end
end KWZ.Short
