import LightPlan

set_option autoImplicit false
open Finset
namespace Sauer.Light
open Small Switches
variable {α : Type*} [DecidableEq α]
variable {k r d : ℕ} {F X B P C H : Family α} {U V A : Finset α}

/-- The first conclusion in Section 11, without fixing the rank.
    A minimal violation refers to full covering of arbitrary set families. -/
theorem obstruction (sz : Uniform (r+1) F) (bad : ¬Paid r F)
    (small : ∀ X ⊂ F, Paid r X)
    (n : A.Nonempty) (pos : 0 < k) (e : A.card + k = r)
    (live : (core A F).Nonempty) :
    ∃ X ⊆ core A F, (∀ U ∈ X, Shaded k (core A F) U) ∧ ¬Paid k X := by
  by_contra absent
  have good : Deficit k (core A F) 0 := by
    intro X x y
    have payX : Paid k X := by
      by_contra z
      exact absent ⟨X,x,y,z⟩
    exact payX
  obtain ⟨P,j,p,C,cs,hit,cost⟩ := good.except (core_size sz e) pos
  obtain ⟨T,t⟩ := live
  have rest : unpaid F (payments A P C) ⊂ F := by
    refine ⟨filter_subset _ _,?_⟩
    intro eq
    exact miss_core n hit (eq (at_core.mp t).2) subset_union_left
  exact bad (combine sz e n j p cs hit cost (small _ rest))

end Sauer.Light
