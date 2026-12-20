module

public import Audit.PairLabels
public import Audit.TwoCuts

/-! A pairing graph, with edges indexed by the ordered tuples themselves.
No identification of parallel edges, even when they share both states. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset
open scoped Classical
variable {X I : Type*}

def degree (T : Finset (Edge X I)) (b : Bool) (s : State X I) :=
  (T.filter fun e => state b e = s).card

def lowerDeg (T : Finset (Edge X I)) (m : ℝ) : Prop :=
  ∀ b, ∀ s ∈ T.image (state b), m ≤ (degree T b s:ℝ)

theorem plain (T : Finset (Edge X I)) (b : Bool) (s : State X I) :
    Peel.degree (state b) (fun _ => 1) T s = (degree T b s:ℝ) := by
  unfold Peel.degree degree
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply congrArg (fun F : Finset (Edge X I) => (F.card:ℝ))
  ext e
  simp only [mem_filter]

theorem core {A T : Finset (Edge X I)} (sub : T ⊆ A) (hA : 0 < A.card)
    (half : A.card ≤ 2*T.card) {m : ℝ} (hm : 0 ≤ m)
    (charge : ∀ b, 10*((A.image (state b)).card:ℝ)*m ≤ A.card) :
    ∃ S : Finset (Edge X I), S ⊆ T ∧ S.Nonempty ∧ A.card ≤ 10*S.card ∧ lowerDeg S m := by
  have sums : ∀ F : Finset (Edge X I), (∑ _ ∈ F, (1:ℝ)) = F.card := by simp
  let d₀ : DecidableEq (State X I) := inferInstance
  have hl : ∀ b (d : DecidableEq (State X I)),
      10*((@Finset.image _ _ d (state b) A).card:ℝ)*m ≤ ∑ _ ∈ A, (1:ℝ) := by
    intro b d
    rw [sums,Subsingleton.elim d d₀]
    exact charge b
  have ht : 2*(∑ _ ∈ A, (1:ℝ)) < 5*(∑ _ ∈ T, (1:ℝ)) := by
    rw [sums,sums]
    exact_mod_cast (show 2*A.card < 5*T.card by omega)
  obtain ⟨S,hsub,hne,hloss,hl',hr'⟩ := Peel.two_tests (state false) (state true)
    (fun _ => 1) sub (fun _ _ => zero_le_one) hm hm (hl false _) (hl true _) ht
  rw [sums,sums,sums] at hloss
  have ht' : (A.card:ℝ) ≤ 2*T.card := by exact_mod_cast half
  have hs' : (A.card:ℝ) ≤ 10*S.card := by linarith
  refine ⟨S,hsub,hne,by exact_mod_cast hs',?_⟩
  intro b s hs
  rw [← plain]
  have hs' : ∀ d : DecidableEq (State X I), s ∈ @Finset.image _ _ d (state b) S := by
    intro d
    rw [Subsingleton.elim d d₀]
    exact hs
  cases b
  · exact (hl' _ (hs' _)).1
  · exact (hr' _ (hs' _)).1

def edgeLabels (e : Edge X I) : Finset (X ⊕ I) :=
  {.inl e.z,.inr (e.wit false),.inr (e.wit true)}

def stateLabels (s : State X I) : Finset X :=
  {s.2.2.2.2.1,s.2.2.2.2.2}

def withEdge (S : Finset (Edge X I)) (b : Bool) (s : State X I) (u : X ⊕ I) :=
  S.filter fun e => state b e=s ∧ u ∈ edgeLabels e

def withNext (S : Finset (Edge X I)) (b : Bool) (s : State X I) (x : X) :=
  S.filter fun e => state b e=s ∧ x ∈ stateLabels (state (!b) e)

variable [Fintype X] (D : Board X I)

theorem withEdge_le {S : Finset (Edge X I)} {K : ℕ} {t : ℝ}
    (hc : ∀ e ∈ S, Legal D e ∧ costs D K e)
    (hs : ∀ a s i, ((fibre S a s i).card:ℝ) ≤ t)
    (ht : ((K*D.p:ℕ):ℝ)^2 ≤ t)
    (b : Bool) (s : State X I) (u : X ⊕ I) :
    ((withEdge S b s u).card:ℝ) ≤ 2*t := by
  rcases u with z|i
  · have h : withEdge S b s (.inl z) ⊆ byRow S (b,false) false s z := by
      intro e he
      obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp he
      simp [edgeLabels] at h₃
      exact mem_filter.mpr ⟨h₁,h₂,h₃.symm⟩
    have hd := (card_le_card h).trans (row_cost D hc (b,false) false s z)
    have hd' : ((withEdge S b s (.inl z)).card:ℝ) ≤ ((K*D.p:ℕ):ℝ)^2 := by exact_mod_cast hd
    linarith [sq_nonneg ((K*D.p:ℕ):ℝ)]
  · have h : withEdge S b s (.inr i) ⊆ fibre S (b,false) s i ∪ fibre S (b,true) s i := by
      intro e he
      obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp he
      simp [edgeLabels] at h₃
      rcases h₃ with h₃|h₃
      · exact mem_union_left _ (mem_filter.mpr ⟨h₁,h₂,h₃.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h₁,h₂,h₃.symm⟩)
    apply le_trans (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _)))
    rw [Nat.cast_add,two_mul]
    exact add_le_add (hs _ _ _) (hs _ _ _)

theorem withNext_le {S : Finset (Edge X I)} {K : ℕ}
    (hc : ∀ e ∈ S, Legal D e ∧ costs D K e)
    (b : Bool) (s : State X I) (x : X) :
    (withNext S b s x).card ≤ 2*(K*D.p)^2 := by
  have h : withNext S b s x ⊆ byRow S (b,false) true s x ∪ byRow S (b,true) true s x := by
    intro e he
    obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp he
    simp [stateLabels,state] at h₃
    rcases h₃ with h₃|h₃
    · exact mem_union_left _ (mem_filter.mpr ⟨h₁,h₂,h₃.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₁,h₂,h₃.symm⟩)
  apply le_trans ((card_le_card h).trans (card_union_le _ _))
  rw [two_mul]
  exact Nat.add_le_add (row_cost D hc _ _ _ _) (row_cost D hc _ _ _ _)

end Turaudit.Pairing
