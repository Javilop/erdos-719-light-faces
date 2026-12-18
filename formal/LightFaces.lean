import LightWeighted
import LinkEnd

set_option autoImplicit false
open Finset
namespace Sauer.Light
open Small Switches
variable {α : Type*} [DecidableEq α]
variable {k r d : ℕ} {F X B P C H : Family α} {U V A : Finset α}

def faces (k : ℕ) (U : Finset α) := U.powersetCard k

def light (k : ℕ) (F : Family α) (v : Finset α) : Prop :=
  (F.filter fun x => v ∈ faces k x).card ≤ 2

def Shaded (k : ℕ) (F : Family α) (U : Finset α) : Prop :=
  ∀ v ∈ faces k U, ¬ light k F v

def Deficit (k : ℕ) (F : Family α) (d : ℕ) : Prop :=
  ∀ X ⊆ F, (∀ U ∈ X, Shaded k F U) →
  ∃ P ⊆ X, Packed P ∧ ∃ C, Uniform k C ∧ Covers X C ∧ C.card ≤ k * P.card + d

def OneLight (k : ℕ) (F : Family α) : Prop :=
  ∀ U ∈ F, ∃ v ∈ U.powersetCard k, (F.filter fun V => v ⊆ V).card ≤ 2

theorem facing (sz : Uniform (k+1) F) (s : P ⊆ F) :
    Match (faces k) P ↔ Packed P := by
  constructor
  · intro h U u V v t
    obtain ⟨A,a,i,j⟩ := t.common (sz _ (s u))
    exact h U u V v A (mem_powersetCard.mpr ⟨i,a⟩) (mem_powersetCard.mpr ⟨j,a⟩)
  · intro h U u V v A a b
    obtain ⟨i,e⟩ := mem_powersetCard.mp a
    have j := (mem_powersetCard.mp b).1
    have g := sz U (s u)
    exact h U u V v (touching_face (g.trans (sz V (s v)).symm) (by omega) i j)

theorem OneLight.deficit (h : OneLight k F) : Deficit k F 0 := by
  intro X i dark
  have empty : X = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro U u
    obtain ⟨v,j,e⟩ := h U (i u)
    refine dark U u v j ((card_le_card ?_).trans e)
    intro V t
    obtain ⟨f,g⟩ := mem_filter.mp t
    exact mem_filter.mpr ⟨f,(mem_powersetCard.mp g).1⟩
  subst X
  exact ⟨∅,Subset.rfl,by simp [Packed],∅,by simp [Uniform],by simp [Covers],by simp⟩

theorem Deficit.mono (h : Deficit k F d) (s : H ⊆ F) : Deficit k H d := by
  intro X i o
  apply h _ (i.trans s)
  intro U u v a b
  apply o U u v a
  exact (card_le_card (filter_subset_filter _ s)).trans b

theorem Deficit.bound (h : Deficit k F d) (sz : Uniform (k+1) F) :
    Residual (faces k) F (light k F) (fun _ => k) (fun _ => 1) d := by
  intro X i o
  obtain ⟨P,p,m,C,u,g,f⟩ := h X i o
  refine ⟨P,p,(facing sz (p.trans i)).mpr m,C,?_,?_⟩
  · intro U x
    obtain ⟨v,vC,a⟩ := g U x
    exact ⟨v,mem_powersetCard.mpr ⟨a,u v vC⟩,vC⟩
  · simpa [Nat.mul_comm] using f

end Sauer.Light
