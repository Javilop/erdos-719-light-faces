import LightBlock

set_option autoImplicit false
open Finset
namespace Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {F X B P Q R : Finset α} {x y z : α} {v : β} {C : Finset β}

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
variable {c : β → M} {b : α → M} {d : M}
variable {L : β → Prop} {a : α → β}

/-- The vertex can be omitted from every incident row without exceeding budget. -/
def Cheap (E : α → Finset β) (F : Finset α) (L : β → Prop) (b : α → M) (c : β → M) : Prop :=
  ∀ x ∈ F, ∀ v ∈ E x, L v → ∑ z ∈ (E x).erase v, c z ≤ b x

/-- Sufficient deficit allowance for all subfamilies without available columns. -/
def Residual (E : α → Finset β) (F : Finset α) (L : β → Prop) (b : α → M) (c : β → M) (d : M) : Prop :=
  ∀ R ⊆ F, (∀ x ∈ R, ∀ v ∈ E x, ¬L v) →
  ∃ P ⊆ R, Match E P ∧ ∃ C, (∀ x ∈ R, Hit E C x) ∧ ∑ v ∈ C, c v ≤ (∑ x ∈ P, b x) + d

omit [DecidableEq α] in
theorem union_bound (h : ∀ z, 0 ≤ c z) (S T : Finset β) :
    ∑ v ∈ S ∪ T, c v ≤ (∑ v ∈ S, c v) + ∑ v ∈ T, c v := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => h _)

omit [DecidableEq α] in
theorem Paired.price (p : Paired E F B L a) (s : B ⊆ F)
    (cheap : Cheap E F L b c) (h : ∀ z, 0 ≤ c z) (i : Q ⊆ B) :
    ∑ v ∈ pay E a Q, c v ≤ ∑ y ∈ Q, b y := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [pay]
  | @insert x Q n ih =>
    have u := i (mem_insert_self x Q)
    have j : Q ⊆ B := (subset_insert _ _).trans i
    rw [sum_insert n]
    unfold pay
    rw [biUnion_insert]
    exact (union_bound h _ _).trans
      (add_le_add (cheap x (s u) _ (p.inside u) (p x u).1) (ih j))

omit [DecidableEq β] [IsOrderedAddMonoid M] in
theorem optimize (E : α → Finset β) (F B : Finset α) (b : α → M) (s : B ⊆ F) :
    ∃ P ⊆ F, Match E P ∧
      (∀ R ⊆ B, Match E R → R.card ≤ (P ∩ B).card) ∧
      ∀ R ⊆ F, Match E R → (R ∩ B).card = (P ∩ B).card →
        ∑ x ∈ R, b x ≤ ∑ x ∈ P, b x := by
  classical
  let G := F.powerset.filter (Match E)
  have hn : G.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Match]⟩⟩
  obtain ⟨A,z,maxA⟩ := exists_max_image G (fun R => (R ∩ B).card) hn
  let T := G.filter (fun R => (R ∩ B).card = (A ∩ B).card)
  have ht : T.Nonempty := ⟨A,mem_filter.mpr ⟨z,rfl⟩⟩
  obtain ⟨P,p,maxP⟩ := exists_max_image T (fun R => ∑ x ∈ R, b x) ht
  obtain ⟨u,g⟩ := mem_filter.mp p
  obtain ⟨r,m⟩ := mem_filter.mp u
  refine ⟨P,mem_powerset.mp r,m,?_,?_⟩
  · intro R i q
    have := maxA R (mem_filter.mpr ⟨mem_powerset.mpr (i.trans s), q⟩)
    rw [inter_eq_left.mpr i] at this
    exact this.trans_eq g.symm
  · intro R i q e
    exact maxP R (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr i,q⟩,e.trans g⟩)

end Sauer.Light
