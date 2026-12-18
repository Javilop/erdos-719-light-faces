import LightLift

set_option autoImplicit false
open Finset
namespace Sauer.Light
open Small Switches
variable {α : Type*} [DecidableEq α]
variable {k r d : ℕ} {F X B P C H : Family α} {U V A : Finset α}

/-- Step costs are additive. A zero charge on each link suffices. -/
inductive Plan (r : ℕ) : Family α → ℕ → Prop
  | empty : Plan r ∅ 0
  | step {H : Family α} {A : Finset α} {k d t : ℕ}
      (n : A.Nonempty) (pos : 0 < k) (e : A.card + k = r)
      (deficit : Deficit k (core A H) d)
      (tail : Plan r (H.filter (fun T => ¬ A ⊆ T)) t) : Plan r H (d+t)

theorem Plan.cover (q : Plan r H d) (sz : Uniform (r+1) H) (sub : F ⊆ H) :
    Full r F d := by
  induction q generalizing F with
  | empty =>
    have : F = ∅ := Subset.antisymm sub (empty_subset _)
    subst F
    exact ⟨∅,Subset.rfl,by simp [Packed],∅,by simp [Uniform],by simp [Covers],by simp⟩
  | @step H A k d t n pos e h _ ih =>
    have uf : Uniform (r+1) F := fun T f => sz T (sub f)
    obtain ⟨P,j,p,C,cs,hit,cost⟩ :=
      (h.mono (core_mono sub)).except (core_size uf e) pos
    apply lift uf e n j p cs hit cost
    apply ih (fun T f => sz T (mem_filter.mp f).1)
    exact fun T f => mem_filter.mpr ⟨sub (mem_filter.mp f).1,miss_core n hit f⟩

/-- Deletion schedule with the one-light-face hypothesis only. -/
inductive Lit (r : ℕ) : Family α → Prop
  | empty : Lit r ∅
  | step {H : Family α} {A : Finset α} {k : ℕ}
      (n : A.Nonempty) (pos : 0 < k) (e : A.card + k = r)
      (light : OneLight k (core A H))
      (tail : Lit r (H.filter (fun T => ¬ A ⊆ T))) : Lit r H

theorem Lit.toPlan (p : Lit r F) : Plan r F 0 := by
  induction p with
  | empty => exact Plan.empty
  | step n pos e light _ ih => exact Plan.step n pos e light.deficit ih

/-- Corollary 3 on arbitrary uniform families. -/
theorem lit_cover (sz : Uniform (r+1) F) (p : Lit r F) : Paid r F :=
  p.toPlan.cover sz Subset.rfl

theorem erdos_719_with_defect {n : ℕ} {S : Family (Fin n)} (h : S.IsUniform r)
    (q : Plan r (simplices S r) d) :
    ∃ D : Finset (Finset (Fin n)), S.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r+1) + d := by
  obtain ⟨P,sub,p,C,cc,hit,ct⟩ := q.cover (fun _ u => (simplex.mp u).1) Subset.rfl
  obtain ⟨D,hd,dt⟩ := partition_of_packing h sub p
  have := after_cover h cc hit
  exact ⟨D,hd,by omega⟩

/-- Problem 719 with the explicit light-face schedule inserted. -/
theorem erdos_719_light :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    Lit r (simplices H r) →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r _ n H q h
  exact erdos_719_with_defect h q.toPlan

theorem erdos_719_dark :
    ∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    Plan r (simplices H r) 0 →
    H.IsUniform r → ∃ D : Finset (Finset (Fin n)),
      H.IsCompleteHypergraphDecomposition r D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1) := by
  intro r _ n H q h
  exact erdos_719_with_defect h q

end Sauer.Light
