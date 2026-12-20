module

public import Audit.TableClean

/-! Fix three axes through a common vertex and count terminal lines, without a loss for multiplicities. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Turaudit.Boards
open SimpleGraph Finset Pairing Low FinCount
open scoped Classical
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {D d q : ℕ}

structure Pencil (G : SimpleGraph W) (q : ℕ) where
  v : W
  axis : Fin 3 → W
  J : Finset W
  atLine : W → Fin 3 → W
  arm : ∀ j ∈ J, ∀ i, Arm G q v j (axis i) (atLine j i)
  proper : ∀ j ∈ J, ∀ i t, i≠t → light G (atLine j i) (atLine j t)

def endpoint (r : Fan W) := r.1.2

theorem fixed_arm {p : Axes W} {r : Fan W} (hr : r ∈ slice (neat G q) axes p)
    (i : Fin 3) : Arm G q p.1 (endpoint r) (p.2 i) (r.2 i).2 := by
  have h := FinCount.mem.mp hr
  rw [← h.2]
  exact fan_mem.mp (mem_filter.mp h.1).1 i

theorem endpoint_inj (p : Axes W) :
    Set.InjOn (endpoint (W:=W)) (slice (neat G q) axes p : Set (Fan W)) := by
  intro r hr s hs h
  have h₁ := FinCount.mem.mp hr
  have h₂ := FinCount.mem.mp hs
  apply fan_ext (mem_filter.mp h₁.1).1 (mem_filter.mp h₂.1).1
    (congrArg (fun t : Axes W => t.1) (h₁.2.trans h₂.2.symm)) h
  intro i
  have a := fixed_arm hr i
  have b := fixed_arm hs i
  exact a.lines.unique a.mid.symm a.tip.symm b.mid.symm (by rw [h];exact b.tip.symm)

theorem pencil_exists (hd : ∀ x, G.degree x ≤ D) (hn : 0 < (neat G q).card) :
    ∃ P : Pencil G q, (neat G q).card ≤ Fintype.card W * D^3 * P.J.card := by
  obtain ⟨r,hr⟩ := card_pos.mp hn
  obtain ⟨p,_,hp⟩ := FinCount.average (fun _ h => frame_mem (G:=G) (q:=q) h)
    ⟨axes r,frame_mem hr⟩
  let R := slice (neat G q) axes p
  let J := R.image endpoint
  have he : ∀ j ∈ J, ∃ z ∈ R, endpoint z=j := fun _ h => mem_image.mp h
  have : Nonempty (Fan W) := ⟨r⟩
  choose! z hz hj using he
  let P : Pencil G q :=
    { v := p.1
      axis := p.2
      J := J
      atLine := fun j i => ((z j).2 i).2
      arm := fun j h i => by
        have ha := fixed_arm (hz j h) i
        rwa [hj j h] at ha
      proper := fun j h => (mem_filter.mp (FinCount.mem.mp (hz j h)).1).2 }
  refine ⟨P,hp.trans (Nat.mul_le_mul (frame_count hd) ?_)⟩
  exact (card_image_of_injOn (s:=R) (endpoint_inj p)).ge

end Turaudit.Boards
