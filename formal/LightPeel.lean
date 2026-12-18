import LightCost

set_option autoImplicit false
open Finset
namespace Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {F X B P Q R : Finset α} {x y z : α} {v : β} {C : Finset β}

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
variable {c : β → M} {b : α → M} {d : M}
variable {L : β → Prop} {a : α → β}

/-- Buy all but a private vertex, retaining the row for the matching.
    The terminal case is exactly the supplied residual estimate. -/
theorem peel (sz : ∀ i ∈ F, 2 ≤ (E i).card) (cheap : Cheap E F L b c)
    (h : ∀ z, 0 ≤ c z) (r : Residual E F L b c d)
    (s : X ⊆ F) (z : Separate E X L) :
    ∃ R ⊆ X, Match E R ∧ ∃ C, (∀ x ∈ X, Hit E C x) ∧
      ∑ v ∈ C, c v ≤ (∑ y ∈ R, b y) + d := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases none : ∀ x ∈ X, ∀ v ∈ E x, ¬L v
    · exact r X s none
    push Not at none
    obtain ⟨x,u,v,w,l⟩ := none
    let A := (E x).erase v
    let Y := X.filter (fun y => ¬Hit E A y)
    have paid : Hit E A x := by
      obtain ⟨i,k⟩ := card_pos.mp
        (show 0 < A.card from by
          unfold A
          rw [card_erase_of_mem w]
          have := sz x (s u)
          omega)
      exact ⟨i,mem_of_mem_erase k,k⟩
    have xi : x ∉ Y := fun g => (mem_filter.mp g).2 paid
    have sub : Y ⊆ X := filter_subset _ _
    have sep : Separate E Y L := fun i f j g => z i (sub f) j (sub g)
    obtain ⟨R,i,m,C,hit,cost⟩ :=
      ih Y ⟨sub,fun y => xi (y u)⟩ (sub.trans s) sep
    have ok : Clear E R x := by
      intro y yR a a1 a2
      have g := i yR
      by_cases e : a = v
      · have d' := z x u y (sub g) v l w (e ▸ a2)
        exact xi (d' ▸ g)
      exact (mem_filter.mp g).2 ⟨a,a2,mem_erase.mpr ⟨e,a1⟩⟩
    refine ⟨insert x R,insert_subset u (i.trans sub),m.push ok,A ∪ C,?_,?_⟩
    · intro y xy
      by_cases p : Hit E A y
      · obtain ⟨a,g,k⟩ := p
        exact ⟨a,g,mem_union_left _ k⟩
      obtain ⟨a,g,k⟩ := hit y (mem_filter.mpr ⟨xy,p⟩)
      exact ⟨a,g,mem_union_right _ k⟩
    · rw [sum_insert (fun mem => xi (i mem)),add_assoc]
      exact (union_bound h A C).trans (add_le_add (cheap x (s u) v w l) cost)

end Sauer.Light
