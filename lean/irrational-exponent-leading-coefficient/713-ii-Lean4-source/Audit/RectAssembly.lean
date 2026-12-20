module

public import Audit.RectTwice
public import Audit.LongLoop
public import Audit.PairSequence

/-! The finite small-set theorem for actual subgraphs of an ordinary host. It only requests the local pair-cubic estimate in addition to size conditions and freeness. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W P L : Type*} [Fintype W] [Fintype P] [Fintype L]
    {J I : Reln W} {G : SimpleGraph W} {s : Scale} {C b n m : ℕ}
    {hn : R0.Legal n} {F : P → L → Prop}

def PairCubic (G : SimpleGraph W) (C : ℕ) :=
  ∀ (J : Reln W), Inside G J → ∀ D : ℕ, (∀ x, deg J x ≤ D) →
    (∀ y, deg (rev J) y ≤ D) → cubic J ≤ C*(edges J*D^2)

theorem PairCubic.scaled (hc : PairCubic G C) (hc' : Up s C s.ε) (hh : Inside G J)
    {a d : ℝ} (he : Up s (edges J) a) (hf : ∀ x, Up s (deg J x) d)
    (hg : ∀ i, Up s (deg (rev J) i) d) :
    Up s (cubic J) (a+2*d+s.ε) := by
  have hd : Up s ⌊s.N^d⌋₊ d := ⟨Nat.floor_le (Real.rpow_nonneg s.pos.le _)⟩
  exact ((hc'.mul (he.mul (hd.pow 2))).sub (hc J hh _ (fun x => Nat.le_floor (hf x).val)
    (fun i => Nat.le_floor (hg i).val))).relax (by push_cast;linarith)

structure Budget (s : Scale) (size b C m : ℕ) : Prop where
  binsOK : Up s (bins size) s.ε
  blocks : Up s (4*b+2) s.ε
  colour : ((8:ℝ)^(4*b+7))^2 ≤ s.N^s.ε
  cube : Up s C s.ε
  walk : Pairing.Ready m (1/s.N^(2*s.ε)) (s.N^(4:ℝ))

theorem assemble (he : Glue.Edge F) (hl : n+1=2*(m+1)) (hg : Inside G J)
    (hf : (Glue.final (Glue.triple (Glue.small hn)) F).Free G)
    (hc : PairCubic G C)
    (hb : Budget s (Fintype.card W) (Glue.avoidSize (Glue.small hn) F) C m)
    (hD : ∀ x, Up s (deg J x) (1+s.ε)) (hH : ∀ i, Up s (deg (rev J) i) (1+s.ε)) :
    Inputs s J (Glue.avoidSize (Glue.small hn) F) where
  binsOK := hb.binsOK
  blocks := hb.blocks
  colour := hb.colour
  row := hD
  ptr := hH
  cube hi ha hd hh := ⟨hc.scaled hb.cube (hg.sub hi) ha hd hh,hc.scaled hb.cube (hg.sub hi).dual
    (by rwa [edges_rev]) hh hd⟩
  force hi h₁ h₂ h₃ h₄ h₅ h₆ :=
    forcing he (hg.sub hi) hf h₁ h₂ h₃ h₄ h₅ hl
      (Real.one_le_rpow s.one.le (by linarith [s.ep]))
      (hb.walk.relax (LossPower.raise s.one (Nat.cast_nonneg _) h₆.val 2 (by norm_num)))

def tableOf (D : Pairing.Board W W) : Reln W := fun x i => i ∈ D.N x

theorem small_set {D : Pairing.Board W W}
    (he : Inputs s (tableOf D) b) (V : Finset W) (hv : Up s V.card (2/3+10*s.ε)) :
    (∑ x, (((V.filter fun i => i ∈ D.N x).card:ℝ))^2) < s.N^(2-10*s.ε) := by
  let K := rev (cutRows (rev (tableOf D)) V)
  have hs : Sub K (tableOf D) := (cut_le (rev (tableOf D)) V).dual
  have hu : order (rev K) ≤ V.card := by
    apply card_le_card
    intro x hx
    obtain ⟨i,hi⟩ := card_pos.mp ((in_rows _).mp hx)
    exact ((in_nb _).mp hi).1
  have h : ∀ x, (V.filter fun i => i ∈ D.N x) = nb K x := by
    intro x
    ext i
    rw [mem_filter,in_nb]
    rfl
  simp_rw [h]
  exact (he.restrict hs).second (hv.sub hu)

end Turaudit.Rect
