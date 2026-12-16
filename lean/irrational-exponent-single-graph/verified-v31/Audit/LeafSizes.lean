module

public import Audit.LeafDensity

/-! Sizes and two-sided density of the actual graph of roots. The rich-family estimate is for distinct lines, not just for distinct observation pairs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

def abundant (T : Tables s G q) (J : Finset (Leaf W)) (P : Finset W) (h : ℝ) :=
  (strong T J P h).image (main T)

theorem abundant_size (h₀ : Ambient G N h q) (hj : leafMin N ≤ ((leaves T A a).card:ℝ)) :
    richMin N ≤ ((abundant T (leaves T A a) (points T (leaves T A a) (threshold N)) h).card:ℝ) := by
  unfold abundant
  rw [card_image_iff.mpr]
  · exact strong_many h₀ hj
  · exact fun _ he _ hf hh => by_main (strong_iff.mp he).1 (strong_iff.mp hf).1 hh

theorem abundant_degree (hj : j∈abundant T J P h) : 3*h/4 ≤ ((near G P j).card:ℝ) := by
  obtain ⟨_,he,rfl⟩ := on_image.mp hj
  exact (strong_iff.mp he).2

theorem abundant_lines (h₀ : Ambient G N h q) (T : Tables s G q) (J : Finset (Leaf W))
    (P : Finset W) : abundant T J P h ⊆ lines G P (threshold N) := by
  intro j hj
  have hl := (threshold_room h₀.large).trans h₀.lower
  exact line_iff.mpr ((show threshold N ≤ 3*h/4 by linarith only [hl,h₀.pos]).trans
    (abundant_degree hj))

theorem abundant_dense (T : Tables s G q) (J : Finset (Leaf W)) (P : Finset W) (h : ℝ) :
    Dense G h (abundant T J P h) P :=
  choice_ge fun _ hj => abundant_degree hj

structure Density (G : SimpleGraph W) (N h : ℝ) (P L : Finset W) : Prop where
  points : sideMin N ≤ (P.card:ℝ)
  lines : sideMin N ≤ (L.card:ℝ)
  many : Dense G h P L
  strong : ∃ S ⊆ L, richMin N ≤ (S.card:ℝ) ∧ Dense G h S P

theorem pool_density (h₀ : Ambient G N h q) (hj : leafMin N ≤ ((leaves T A a).card:ℝ)) :
    let P := points T (leaves T A a) (threshold N)
    Density G N h P (lines G P (threshold N)) := by
  let J := leaves T A a
  let P := points T J (threshold N)
  have he := abundant_size h₀ hj
  have hd := abundant_dense T J P h
  have hs := hd.lower h₀ he (to_points h₀.large)
  have ht := (point_room h₀.large).trans hs
  have hm := line_dense h₀ ht
  exact ⟨ht,hm.lower h₀ hs (to_lines h₀.large),hm,_,abundant_lines h₀ T J P,he,hd⟩

omit [Fintype W] in
theorem Density.both (hd : Density G N h P L) (hn : 0<N) :
    (∃ x∈P, 3*h/4 ≤ ((near G L x).card:ℝ)) ∧
      (∃ j∈L, 3*h/4 ≤ ((near G P j).card:ℝ)) := by
  have hp : P.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0<sideMin N from rpow_pos_of_pos hn _).trans_le hd.points)
  obtain ⟨S,hs,hc,he⟩ := hd.strong
  have hu : S.Nonempty := card_pos.mp (by
    exact_mod_cast (show 0<richMin N from rpow_pos_of_pos hn _).trans_le hc)
  obtain ⟨j,hj,ha⟩ := high_row he hu
  exact ⟨high_row hd.many hp,j,hs hj,ha⟩

end Turaudit.LeafSupply
