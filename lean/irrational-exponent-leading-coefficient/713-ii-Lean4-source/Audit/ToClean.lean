module

public import Audit.KeepCore

/-! Reindexing the forbidden graph does not change the class of hosts.
Connect the two quantitative bounds on the first core to CleanHost. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Core
open SimpleGraph Finset Glue
open scoped Classical

variable {W Z : Type*} [Fintype W]

def numbered (G : SimpleGraph W) :=
  G.map (Fintype.equivFin W).toEmbedding

def iso (G : SimpleGraph W) : G ≃g numbered G :=
  SimpleGraph.Iso.map (Fintype.equivFin _) G

theorem free_numbered {F : SimpleGraph W} {G : SimpleGraph Z} :
    (numbered F).Free G ↔ F.Free G := by
  exact ⟨fun h e => h ((show numbered F ⊑ F from ⟨(iso F).symm.toCopy⟩).trans e),
    fun h e => h ((show F ⊑ numbered F from ⟨(iso F).toCopy⟩).trans e)⟩

theorem shape_numbered {F : SimpleGraph W} (h : Shape F) : Shape (numbered F) :=
  ⟨(iso F).connected_iff.mp h.1, Colorable.of_hom (iso F).symm.toCopy.toHom h.2.1,
   fun q => h.2.2.1 (q.trans ⟨(iso F).symm.toCopy⟩),
   fun q => h.2.2.2 ((iso F).isAcyclic_iff.mpr q)⟩

variable {U V P L : Type*} [Fintype U] [Fintype V] [Fintype P] [Fintype L]
  (B : Block U V) {I : P → L → Prop} {k n T : ℕ}

theorem to_clean_copy (e : Edge I) {J G : SimpleGraph (Fin n)} (hn : 0 < n)
    {E h : ℝ} (he : E/4 ≤ (edges J:ℝ)) (scale : (n:ℝ)*h=E/8)
    (big : 8*(avoidSize B I:ℝ) < h)
    (hf : (numbered (final (triple B) I)).Free J)
    (hb : J.IsBipartite) (hd : ∀ x, J.degree x ≤ Cap.cap n (degreePower k))
    (hg : First J G h) (mass : (heavy G T:ℝ) < (Real.sqrt n)^(4-delta k))
    (few : 160*(failures B G (4*avoidSize B I):ℝ) ≤ E*h^2) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H ⊑ J ∧ CleanHost (numbered (Inc.graph I)) k T n h H := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hh : 0 < h := lt_of_le_of_lt (by positivity) big
  have scale' : (Fintype.card (Fin n):ℝ)*h=E/8 := by simpa using scale
  obtain ⟨Y,hy,hmin,hsize⟩ := two_peels B _ hh scale' he hg.min hg.pay few
  obtain ⟨m,H,hm,⟨f⟩,heq,hdeg⟩ := compress Y hmin
  have hsub := hy.trans (cleared_le B G (4*avoidSize B I))
  let g := (Copy.ofLE _ _ hsub).comp f
  let j := (Copy.ofLE _ _ hg.sub).comp g
  have hbig : ∀ x, 8*avoidSize B I < H.degree x := fun x =>
    by exact_mod_cast (big.trans_le (hdeg x))
  have hfree : (Inc.graph I).Free H := by
    apply unmarked_free B e g
    · exact fun a => free_numbered.mp hf (a.trans_le hg.sub)
    · intro x
      have ht := hbig x
      omega
    · exact fun x => (hbig x).trans_le (g.degree_le x)
    · intro x y hxy
      exact (hy (f.toHom.map_adj hxy)).2.1
  rw [Fintype.card_fin] at hm
  refine ⟨m,H,⟨j⟩,hm,free_numbered.mpr hfree,Colorable.of_hom j.toHom hb,?_,hdeg,?_,?_⟩
  · have hc : H.edgeFinset.card = edges Y := heq
    rw [hc,scale]
    linarith
  · exact fun x => (j.degree_le x).trans (hd _)
  · exact lt_of_le_of_lt (Nat.cast_le.mpr (heavy_copy g T)) mass

theorem to_clean (e : Edge I) {J G : SimpleGraph (Fin n)} (hn : 0 < n)
    {E h : ℝ} (he : E/4 ≤ (edges J:ℝ)) (scale : (n:ℝ)*h=E/8)
    (big : 8*(avoidSize B I:ℝ) < h)
    (hf : (numbered (final (triple B) I)).Free J)
    (hb : J.IsBipartite) (hd : ∀ x, J.degree x ≤ Cap.cap n (degreePower k))
    (hg : First J G h) (mass : (heavy G T:ℝ) < (Real.sqrt n)^(4-delta k))
    (few : 160*(failures B G (4*avoidSize B I):ℝ) ≤ E*h^2) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), CleanHost (numbered (Inc.graph I)) k T n h H := by
  obtain ⟨m,H,_,hH⟩ := to_clean_copy B e hn he scale big hf hb hd hg mass few
  exact ⟨m,H,hH⟩

end Turaudit.Core
