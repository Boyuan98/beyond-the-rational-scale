module

public import Audit.HighSurvey

/-! Convert a saving in the number of distinct projected triples back to a saving against the original ordered-pair count. This avoids an assumption of uniform multiplicity after exclusions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.High
open Finset SimpleGraph Pairing Cubic Rect
open scoped Classical
variable {W : Type*} {D : Board W W} {G : SimpleGraph W} {n m P d w j : ℕ}
    {T U Y : Finset (Edge W W)} {q : Colour.Tuple W W} {hn : R0.Legal n} {b : Bool}
    {x : Scale} {t r a s f : ℝ}

structure Sizes (x : Scale) (D : Board W W) (j P d : ℕ) (t r a s : ℝ) : Prop where
  fee : Up x (2048*j) (x.ε/10)
  size : Up x P (t+x.ε)
  size' : Down x P (t-x.ε/10)
  label : Up x d (r-a+x.ε)
  label' : Down x d (r-a-x.ε/10)
  shared : Up x D.d (r+x.ε/10)
  lines : Up x D.p (s+x.ε)

theorem ratio (h : Survey D T Y P d w) (hu : U ⊆ T) (hq : q ∈ T.image pole)
    (hD : 0<D.d) (hs : Sizes x D j P d t r a s)
    (hb : Up x (support U q).card (Rich.wanted t r a-x.ε)) :
    32*j*(panel U q).card ≤ (panel Y q).card := by
  have hh : 2048*j*D.d*(support U q).card ≤ (P*d)^2 := by
    apply Rich.compare ((hs.fee.mul hs.shared).mul hb) ((hs.size'.mul hs.label').pow 2)
    unfold Rich.wanted
    push_cast
    linarith [x.ep]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 64*D.d)
  calc
    _ ≤ 64*D.d*(32*j*((support U q).card*w^2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (panel_mass h hu q))
    _ = 2048*j*D.d*(support U q).card*w^2 := by ring
    _ ≤ (P*d)^2*w^2 := Nat.mul_le_mul_right _ hh
    _ = (P*d*w)^2 := by ring
    _ ≤ _ := h.baseline q hq

theorem add_panels (h : Survey D T Y P d w) (hu : U ⊆ T)
    (hb : ∀ q ∈ T.image pole, 32*j*(panel U q).card ≤ (panel Y q).card) :
    32*j*U.card ≤ Y.card := by
  have hx : ∀ e ∈ U, pole e ∈ T.image pole := fun _ he => mem_image_of_mem _ (hu he)
  rw [FinCount.split hx,mul_sum,FinCount.split (S:=Y) (T:=Y.image pole)
    (fun _ he => mem_image_of_mem pole he)]
  apply (sum_le_sum hb).trans
  exact sum_le_sum_of_subset_of_nonneg (image_mono _ h.sub) fun _ _ _ => Nat.zero_le _

variable {A B : Type*} [Fintype W] [Fintype A] [Fintype B] {I : A → B → Prop}

theorem counted (e : Glue.Edge I) (hf : (Glue.final (Glue.triple (Glue.small hn)) I).Free G)
    (hg : Inside G (tableOf D)) (hl : ∀ E ∈ T, Legal D E)
    (hm : Rich.Margins x t r a s f) (hs : Rich.Setup x n (4*Glue.avoidSize (Glue.small hn) I) m)
    (h : Survey D T Y P d w) (hz : Sizes x D j P d t r a s)
    (hu : U ⊆ T) (hc : ∀ E ∈ U, busy D (Rich.cut x f) E ∧
      classOf hn G (4*Glue.avoidSize (Glue.small hn) I) b E) :
    32*j*U.card ≤ Y.card := by
  apply add_panels h hu
  intro q hq
  have hd : 0<D.d := by
    obtain ⟨E,hE,_⟩ := mem_image.mp hq
    have he := hl E hE
    exact (card_pos.mpr ⟨E.c,mem_inter.mpr ⟨he.c,(on_short D (he.common false)).2.1⟩⟩).trans_le
      (D.width_sel _ _ he.z)
  apply ratio h hu hq hd hz
  have hh := (h.people q).sub (image_mono revTrip (panel_sub hu q))
  exact Rich.sparse e hf hm hs hh hz.size hz.label
    (rich_rows (fun _ he => hl _ (hu he)) hg (fun _ he => (hc _ he).1) q)
    hz.lines b (by_type (fun _ he => (hc _ he).2) q)

end Turaudit.High
