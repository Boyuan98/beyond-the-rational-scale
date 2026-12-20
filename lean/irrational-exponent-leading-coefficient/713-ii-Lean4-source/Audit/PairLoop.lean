module

public import Audit.PairPrune
public import Audit.LongLoop

/-! The end of §§14.5–6, with the lower bound on total pairs and the
exclusions at fixed thresholds still supplied as hypotheses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Pairing
open Finset Darts Filter Real Topology PowScale
open scoped Classical
variable {X I : Type*}

def table : Table (State X I) (Edge X I) (X ⊕ I) X where
  loc := state
  lab := edgeLabels
  tag := stateLabels
  w _ := 1

def separated (E : Edge X I) : Prop :=
  Disjoint (stateLabels (state false E)) (stateLabels (state true E))

theorem two {Z : Type*} [DecidableEq Z] (a b : Z) :
    ({a,b} : Finset Z).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem three {Z : Type*} [DecidableEq Z] (a b c : Z) :
    ({a,b,c} : Finset Z).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (two _ _) _)

variable (S : Finset (Edge X I))

theorem tally (b : Bool) (y : State X I) :
    total table S b y = degree S b y := by
  unfold total billAt degree
  simp only [table,and_true,sum_const,nsmul_eq_mul,mul_one]

theorem edge_tally (b : Bool) (y : State X I) (i : X ⊕ I) :
    billAt table S b y (fun _ e => i ∈ table.lab e) = (withEdge S b y i).card := by
  unfold billAt withEdge
  simp only [table,sum_const,nsmul_eq_mul,mul_one]
  apply congrArg (fun A : Finset (Edge X I) => (A.card:ℝ))
  congr 1

theorem tag_tally (b : Bool) (y : State X I) (i : X) :
    billAt table S b y (fun j e => i ∈ table.tag (table.loc (!j) e)) =
      (withNext S b y i).card := by
  unfold billAt withNext
  simp only [table,sum_const,nsmul_eq_mul,mul_one]
  apply congrArg (fun A : Finset (Edge X I) => (A.card:ℝ))
  congr 1

theorem rare {ρ : ℝ} (h : LabelControl S ρ) : Rare table S 3 ρ := by
  let d₀ : DecidableEq (State X I) := inferInstance
  have im : ∀ b y (d : DecidableEq (State X I)), y ∈ @Finset.image _ _ d (state b) S →
      y ∈ @Finset.image _ _ d₀ (state b) S := by
    intro b y d
    rw [Subsingleton.elim d d₀]
    exact id
  refine ⟨?_,?_,?_,?_⟩
  · intro e _
    exact_mod_cast (three (Sum.inl e.z) (Sum.inr (e.wit false)) (Sum.inr (e.wit true)))
  · intro b y _
    exact_mod_cast (two y.2.2.2.2.1 y.2.2.2.2.2).trans (show 2 ≤ 3 by decide)
  · intro b y hy i
    rw [edge_tally,tally]
    exact (h b _ (im b y (fun a c => Classical.propDecidable (a=c)) hy)).1 i
  · intro b y hy i
    rw [tag_tally,tally]
    exact (h b _ (im b y (fun a c => Classical.propDecidable (a=c)) hy)).2 i

theorem size {m : ℝ} (h : ∀ j, ((S.image (state j)).card:ℝ) ≤ m) :
    (Fintype.card (Vert table S):ℝ) ≤ 2*m := by
  let d₀ : DecidableEq (State X I) := inferInstance
  have ha : ∀ j (d : DecidableEq (State X I)),
      ((@Finset.image _ _ d (state j) S).card:ℝ) ≤ m := by
    intro j d
    rw [Subsingleton.elim d d₀]
    exact h j
  rw [support_size,Nat.cast_add,two_mul]
  exact add_le_add (ha true _) (ha false _)

theorem loop_mono {A : Finset (Edge X I)} {l : ℕ} (h : S ⊆ A) (hl : Loop table S l) :
    Loop table A l := by
  obtain ⟨E,b,hE,hg,he,ht⟩ := hl
  exact ⟨E,b,fun i => h (hE i),hg,he,ht⟩

theorem paired_walk {Z J : ℕ → Type*} [∀ n, Fintype (Z n)] [∀ n, Fintype (J n)]
    (b : Base) (D : ∀ n, Board (Z n) (J n)) (T : ∀ n, Finset (Edge (Z n) (J n)))
    (K g m : ℕ → ℕ) {r s κ e G : ℝ} (h : WalkData b D T K g r s κ e G)
    (hl : Length b m) (hc : ∀ᶠ n in atTop, ∀ E ∈ T n, separated E) :
    ∀ᶠ n in atTop, Loop table (T n) (2*(m n+1)) := by
  obtain ⟨δ,hd,ht⟩ := pruned_pairs b D T K g h
  filter_upwards [ht,hc,b.pos,long_enough hl hd (by norm_num : (0:ℝ) ≤ 3) 8]
    with n hp ha hn hw
  obtain ⟨A,hs,hne,_,hu,hf⟩ := hp
  have hv : Valid table A := ⟨fun _ _ => zero_lt_one,fun E hE => ha E (hs hE)⟩
  exact loop_mono _ hs (loop table A hv (rare A hf) hne (by norm_num)
    (rpow_nonneg hn.le _) _ (hw _ (size A hu)))

end Turaudit.Pairing
