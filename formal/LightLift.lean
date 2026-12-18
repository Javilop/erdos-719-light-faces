import LightException

set_option autoImplicit false
open Finset
namespace Sauer.Light
open Small Switches
variable {α : Type*} [DecidableEq α]
variable {k r d : ℕ} {F X B P C H : Family α} {U V A : Finset α}

def Full (r : ℕ) (F : Family α) (d : ℕ) : Prop :=
  ∃ P ⊆ F, Packed P ∧ ∃ C, Uniform r C ∧ Covers F C ∧ C.card ≤ r * P.card + d

theorem price (e : A.card + k = r) (s : C.card ≤ k * P.card + d) :
    (payments A P C).card ≤ r * P.card + d := by
  have b : (bases A P).card ≤ P.card * A.card := by
    refine card_biUnion_le.trans ?_
    have h : (∑ U ∈ P, (A.image (fun a => (A ∪ U).erase a)).card) ≤
        ∑ _U ∈ P, A.card := sum_le_sum fun _ _ => card_image_le
    simpa using h
  have l : (liftRows A (C.filter (Disjoint A))).card ≤ C.card :=
    card_image_le.trans (card_filter_le _ _)
  apply (card_union_le _ _).trans
  refine (Nat.add_le_add (l.trans s) b).trans ?_
  rw [← e]
  exact le_of_eq (by ring)

variable {t : ℕ}

theorem lift (sz : Uniform (r+1) F) (e : A.card + k = r)
    (n : A.Nonempty) (j : P ⊆ core A F) (p : Packed P)
    (s : Uniform k C) (cov : Covers (core A F \ P) C) (cost : C.card ≤ k * P.card + d)
    (remains : Full r (unpaid F (payments A P C)) t) : Full r F (d + t) := by
  obtain ⟨N,ns,pn,B,bs,bc,bn⟩ := remains
  obtain ⟨pm,eq⟩ := lift_pack j p
  have within : N ⊆ F := fun _ x => (mem_filter.mp (ns x)).1
  have sep := (untouched n cov).mono Subset.rfl ns
  refine ⟨liftRows A P ∪ N,union_subset (lift_sub j) within,sep.combine pm pn,?_⟩
  rw [card_union_of_disjoint sep.disjoint]
  let L := payments A P C
  refine ⟨L ∪ B,?_,?_,?_⟩
  · intro X x
    exact (mem_union.mp x).elim (payment_size sz e j s X) (bs X)
  · intro T t
    by_cases h : ∃ X ∈ L, X ⊆ T
    · obtain ⟨X,x,z⟩ := h
      exact ⟨X,mem_union_left _ x,z⟩
    · obtain ⟨X,x,z⟩ := bc _ (mem_filter.mpr ⟨t,h⟩)
      exact ⟨X,mem_union_right _ x,z⟩
  · rw [eq,Nat.mul_add]
    refine (card_union_le _ _).trans ((Nat.add_le_add (price e cost) bn).trans ?_)
    exact le_of_eq (by ring)

end Sauer.Light
