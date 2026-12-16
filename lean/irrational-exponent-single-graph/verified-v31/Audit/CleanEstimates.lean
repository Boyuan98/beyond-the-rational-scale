module

public import Audit.CleanWitness
public import Audit.UpperBridge

/-! One-host conversion, independent of the gadget used to supply the two estimates. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue Filter Real
open scoped Classical
variable {U V P L : Type*} [Fintype U] [Fintype V] [Fintype P] [Fintype L]
    (B : Block U V) {I : P → L → Prop} {k T n : ℕ}

theorem draw_of_estimates (e : Edge I) (hn : 0<n)
    (big : ∀ E : ℝ, (n:ℝ)^alpha k ≤ E → 8*(avoidSize B I:ℝ)<E/(8*n))
    (mass : ∀ G : SimpleGraph (Fin n), (final (triple B) I).Free G →
      G.IsBipartite → (∀ x, G.degree x ≤ Cap.cap n (degreePower k)) →
      (heavy G T:ℝ) < (Real.sqrt n)^(4-delta k))
    (few : ∀ (G : SimpleGraph (Fin n)) (E : ℝ), (n:ℝ)^alpha k ≤ E →
      (∀ x, G.degree x ≤ Cap.cap n (degreePower k)) → minimum (E/(8*n)) G →
      (heavy G T:ℝ) ≤ (Real.sqrt n)^(4-delta k) →
      160*(failures B G (4*avoidSize B I):ℝ) ≤ E*(E/(8*n))^2) :
    Draw (final (triple B) I) (numbered (Inc.graph I)) k T n := by
  intro J E hE he hf hb hd
  let h := E/(8*n)
  have hbig : 8*(avoidSize B I:ℝ)<h := big E hE
  have hh : 0 ≤ h := (show 0 ≤ 8*(avoidSize B I:ℝ) by positivity).trans hbig.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : (n:ℝ)*h = E/8 := by unfold h; field_simp
  obtain ⟨G,hg⟩ := first_exists J hh
  have hg' : ∀ x, G.degree x ≤ Cap.cap n (degreePower k) :=
    fun x => (degree_le_of_le hg.sub).trans (hd x)
  have hm' := mass G (fun q => hf (q.trans_le hg.sub)) (Colorable.mono_left hg.sub hb) hg'
  exact to_clean_copy B e hn he hs hbig (free_numbered.mpr hf) hb hd hg hm'
    (few G E hE hg' hg.min hm'.le)

end Turaudit.Core
