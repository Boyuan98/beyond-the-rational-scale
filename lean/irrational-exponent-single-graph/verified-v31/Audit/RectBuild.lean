module

public import Audit.RectBands

/-! One degree band on each side is sufficient. Support estimates use the edge count before the second restriction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Rect
open Finset SimpleGraph
open scoped Classical
variable {W : Type*} [Fintype W] {s : Scale} {J I : Reln W} {D H : ℕ} {a : ℝ}

theorem Band.support (hd : Band J D) (he : Up s (edges J) a)
    {d : ℝ} (hl : Down s D d) : Up s (order J) (a-d+s.ε) :=
  ((s.cost (by decide : 2 ≤ 100)).mul he).div hd.size hl (by linarith)

theorem Band.bound (hd : Band J D) (he : 0 < edges J)
    (hf : ∀ x, Up s (deg J x) a) : Up s D (a+s.ε) := by
  obtain ⟨x,hx⟩ := hd.max he
  exact ((s.cost (by decide : 2 ≤ 100)).mul (hf x)).sub hx |>.relax (by linarith)

theorem extend_band (hb : Up s (bins (Fintype.card W)) s.ε)
    (hp : 0 < edges J) (bh : Band (rev J) H) :
    ∃ (I : Reln W) (D : ℕ) (h g c : ℝ),
      Sub I J ∧ Table s I H D h g c ∧ Band I D ∧ Up s (edges J) (h+g+c+s.ε) := by
  obtain ⟨I,D,hi,bd,he,hc⟩ := band_edges J hb hp
  obtain ⟨x,hx⟩ := s.exponent he
  obtain ⟨h,hh⟩ := s.exponent bh.pos
  obtain ⟨g,hg⟩ := s.exponent bd.pos
  let c := x-h-g
  have hu := hc x hx
  have hv : h+g+c=x := by unfold c;ring
  refine ⟨I,D,h,g,c,hi,⟨fun i => (deg_mono hi.dual i).trans (bh.cap i),bd.cap,hh,hg,
    hv.symm ▸ hx,?_,?_⟩,bd,by rwa [hv]⟩
  · have ha := bh.support (J:=rev J) (by rw [edges_rev];exact hu : Up s (edges (rev J)) (x+s.ε)) hh.lo
    exact (ha.sub (order_le hi.dual)).relax (by linarith)
  · exact (bd.support hx.hi hg.lo).relax (by linarith [s.ep])

theorem square_band (hb : Up s (bins (Fintype.card W)) s.ε)
    (hp : Down s (∑ x, deg J x^2) a) :
    ∃ (I : Reln W) (D : ℕ), Sub I J ∧ Band I D ∧ 0 < edges I ∧
      Down s (edges I * D) (a-s.ε) := by
  obtain ⟨I,D,hi,hd,hl⟩ := choose_band J (fun d => d^2) (by decide) hb hp
  have he := upper I hd.cap
  rw [squares] at he
  exact ⟨I,D,hi,hd,(Nat.pos_of_mul_pos_right (hl.sub he).pos),(hl.sub he)⟩

end Turaudit.Rect
