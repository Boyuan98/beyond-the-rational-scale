module

public import Audit.LeafPools

/-! Retain the actual minimum-degree parameter h. The comparison of q with h uses eta and delta directly; epsilon alone would not suffice for arbitrarily large k. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.LeafSupply
open SimpleGraph Finset Transport Boards Real Filter
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {q K : ℕ} {s : UnitScale}
    {T : Tables s G q} {N h b₀ : ℝ} {A B P L F : Finset W} {x y z a b j : W}
variable {u v : Cell W} {e f : Leaf W} {J I : Finset (Leaf W)}

structure Ambient (G : SimpleGraph W) (N h : ℝ) (q : ℕ) : Prop where
  large : Routing.Large N
  order : (Fintype.card W:ℝ) ≤ N^2
  minimum : ∀ x, h ≤ (G.degree x:ℝ)
  maximum : ∀ x, (G.degree x:ℝ) ≤ high N
  lower : low N ≤ h
  loss : 4 + 3*(q:ℝ) ≤ h/8

theorem ambient {v n m k : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin v)}
    (hn : Routing.Large (Real.sqrt n)) (hw : Ranges (Real.sqrt n) (eta k) (delta k) s q)
    (hh : (n:ℝ)^minPower k ≤ h) (hg : CleanHost H k 2 n h G) :
    Ambient G (Real.sqrt n) h q := by
  let N := Real.sqrt n
  have hr : (n:ℝ) = N^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hc : N^(1-eta k) ≤ h := by
    rw [hr,LossPower.root_pow hn.pos.le,minPower,show 2*((1-eta k)/2)=1-eta k by ring] at hh
    exact hh
  obtain ⟨hv,_,_,_,h₁,h₂,_⟩ := hg
  have hg : (Fintype.card (Fin v):ℝ) ≤ N^2 := by
    rw [Fintype.card_fin,← hr]
    exact_mod_cast hv
  have he : eta k ≤ epsilon := by linarith only [hw.ep,hw.slack]
  refine ⟨hn,hg,h₁,?_,?_,?_⟩
  · intro x
    have h₃ := (Nat.cast_le (α:=ℝ)).mpr (h₂ x)
    exact (h₃.trans (LossPower.cap_range hw.toScale hr).2).trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [he]))
  · exact (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [he])).trans hc
  · have h₄ : (2080:ℝ) ≤ h := hw.large.trans
      ((rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hw.tiny])).trans hc)
    have h₅ : 2080*(q:ℝ) ≤ h :=
      (LossPower.prod hn.one (Nat.cast_nonneg _) hw.large hw.qmax
        (by linarith only [hw.reserve,hw.ep])).trans hc
    linarith only [h₄,h₅]

theorem Ambient.pos (h₀ : Ambient G N h q) : 0 < h :=
  (show 0 < low N from rpow_pos_of_pos h₀.large.pos _).trans_le h₀.lower

theorem Ambient.locations (h₀ : Ambient G N h q) (he : e∈leaves T A a) :
    7*h/8 ≤ ((LeafSupply.locations T e).card:ℝ) := by
  have hi := (Nat.cast_le (α:=ℝ)).mpr (kept_degree he)
  push_cast at hi
  linarith only [hi,h₀.loss,h₀.minimum (main T e)]

end Turaudit.LeafSupply
