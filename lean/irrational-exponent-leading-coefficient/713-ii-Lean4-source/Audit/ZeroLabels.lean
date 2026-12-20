module

public import Audit.ZeroEncode

/-! In a fixed state, prescribe one slot of one step. The chosen
step then fixes the common z, so the other step has at most g options. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Low
open Finset FinCount Pairing
open scoped Classical
variable {X I : Type*} {v : X} {A : Option Bool → I} {T : Finset (Step X I)}
    {g d : ℕ} {S : Finset (Edge X I)}

def entry (s : State X I) (j : Bool) :=
  if j then s.2.2.2.2.2 else s.2.2.2.2.1

theorem reads_entry {e : Edge X I} {a : Bool} {s : State X I}
    (he : state a e=s) (j : Bool) : (readAt j e).r a = entry s j := by
  subst s
  cases j <;> rfl

theorem slots (h : Thin T g d) {U : Finset (Step X I)} (hu : U.card ≤ d)
    {a : Bool} {s : State X I} (j : Bool)
    (hs : ∀ e ∈ S, e ∈ pool v A T ∧ state a e=s ∧ readAt j e ∈ U) :
    S.card ≤ d*g := by
  apply le_trans _ (Nat.mul_le_mul_right g hu)
  apply upper (f:=readAt j) (fun e he => (hs e he).2.2)
  intro t _
  apply le_trans _ (h.xz_lim a (entry s (!j)) t.z)
  apply card_le_card_of_injOn (readAt (!j))
  · intro e he
    obtain ⟨h₁,h₂⟩ := mem.mp he
    obtain ⟨hp,ha,_⟩ := hs e h₁
    have hz : (readAt j e).z=t.z := congrArg Step.z h₂
    exact mem_filter.mpr ⟨(at_pool _ _ _ hp).2.2.1 _,reads_entry ha _,hz⟩
  · intro e he f hf heq
    obtain ⟨h₁,h₂⟩ := mem.mp he
    obtain ⟨h₃,h₄⟩ := mem.mp hf
    exact recover (hs _ h₁).1 (hs _ h₃).1 (h₂.trans h₄.symm) heq

theorem cut_two {P : Edge X I → Bool → Prop} (h : ∀ e ∈ S, ∃ b, P e b)
    (bound : ∀ b, (S.filter fun e => P e b).card ≤ d) : S.card ≤ 2*d := by
  have hs : S ⊆ (S.filter fun e => P e false) ∪ (S.filter fun e => P e true) := by
    intro e he
    obtain ⟨b,hb⟩ := h e he
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hb⟩)
  rw [two_mul]
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add (bound _) (bound _))

theorem edge_count (h : Thin T g d) (hs : S ⊆ pool v A T)
    (a : Bool) (s : State X I) (u : X ⊕ I) :
    (withEdge S a s u).card ≤ 2*(d*g) := by
  rcases u with z|i
  · apply le_trans _ (show d*g ≤ 2*(d*g) by omega)
    apply slots (v:=v) (A:=A) (a:=a) (s:=s) h ((h.xz_lim a (entry s false) z).trans h.order) false
    intro e he
    obtain ⟨ht,ha,hz⟩ := mem_filter.mp he
    simp [edgeLabels] at hz
    exact ⟨hs ht,ha,mem_filter.mpr ⟨(at_pool _ _ _ (hs ht)).2.2.1 _,
      reads_entry ha _,hz.symm⟩⟩
  · apply cut_two (P:=fun e b => e.wit b=i)
    · intro e he
      have hi := (mem_filter.mp he).2.2
      simp [edgeLabels] at hi
      rcases hi with hi|hi
      · exact ⟨false,hi.symm⟩
      · exact ⟨true,hi.symm⟩
    intro j
    apply slots (v:=v) (A:=A) (a:=a) (s:=s) h (h.xw_lim a (entry s j) i) j
    intro e he
    obtain ⟨hf,hi⟩ := mem_filter.mp he
    obtain ⟨ht,ha,_⟩ := mem_filter.mp hf
    exact ⟨hs ht,ha,mem_filter.mpr ⟨(at_pool _ _ _ (hs ht)).2.2.1 _,
      reads_entry ha _,hi⟩⟩

theorem next_count (h : Thin T g d) (hs : S ⊆ pool v A T)
    (a : Bool) (s : State X I) (x : X) :
    (withNext S a s x).card ≤ 2*(d*g) := by
  apply cut_two (P:=fun e b => x=e.row (!a) b)
  · intro e he
    exact from_row (mem_filter.mp he).2.2
  intro j
  apply slots (v:=v) (A:=A) (a:=a) (s:=s) h (h.xy_lim a (entry s j) x) j
  intro e he
  obtain ⟨hf,hi⟩ := mem_filter.mp he
  obtain ⟨ht,ha,_⟩ := mem_filter.mp hf
  exact ⟨hs ht,ha,mem_filter.mpr ⟨(at_pool _ _ _ (hs ht)).2.2.1 _,
    reads_entry ha _,hi.symm⟩⟩

end Turaudit.Low
