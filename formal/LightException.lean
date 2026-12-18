import LightFaces

set_option autoImplicit false
open Finset
namespace Sauer.Light
open Small Switches
variable {α : Type*} [DecidableEq α]
variable {k r d : ℕ} {F X B P C H : Family α} {U V A : Finset α}

omit [DecidableEq α] in
theorem nfaces (sz : U.card = k+1) : (faces k U).card = k+1 := by
  rw [faces,card_powersetCard,sz,Nat.choose_succ_self_right]

/-- Set version, with the extra defect charged only to the shaded rows. -/
theorem Deficit.except (h : Deficit k F d) (sz : Uniform (k+1) F) (hk : 0 < k) :
    ∃ P ⊆ F, Packed P ∧ ∃ C, Uniform k C ∧ Covers (F \ P) C ∧
        C.card ≤ k * P.card + d := by
  have two : ∀ U ∈ F, 2 ≤ (faces k U).card := by
    intro U u
    rw [nfaces (sz U u)]
    omega
  have low : Low (faces k) F (light k F) := fun _ h' => h'
  have cheap : Cheap (faces k) F (light k F) (fun _ => k) (fun _ => 1) := by
    intro U u v a _
    simp [card_erase_of_mem a,nfaces (sz U u)]
  obtain ⟨P,p,m,A,cov,cost⟩ := weighted two low cheap (fun _ => Nat.zero_le _) (h.bound sz)
  let C := A.filter (fun v => v.card = k)
  refine ⟨P,p,(facing sz p).mp m,C,fun _ g => (mem_filter.mp g).2,?_,?_⟩
  · intro U u
    obtain ⟨v,a,b⟩ := cov U u
    obtain ⟨j,e⟩ := mem_powersetCard.mp a
    exact ⟨v,mem_filter.mpr ⟨b,e⟩,j⟩
  · exact (card_filter_le _ _).trans (by simpa [Nat.mul_comm] using cost)

/-- Theorem 1, existence and cost guarantee. -/
theorem one_light (sz : Uniform (k+1) F) (hk : 0 < k) (h : OneLight k F) :
    ∃ P ⊆ F, Packed P ∧ ∃ C, Uniform k C ∧ Covers (F \ P) C ∧ C.card ≤ k * P.card := by
  simpa only [Nat.add_zero] using h.deficit.except sz hk

end Sauer.Light
