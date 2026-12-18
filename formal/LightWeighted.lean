import LightPeel

set_option autoImplicit false
open Finset
namespace Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {F X B P Q R : Finset α} {x y z : α} {v : β} {C : Finset β}

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]
variable {c : β → M} {b : α → M} {d : M}
variable {L : β → Prop} {a : α → β}

/-- Weighted theorem. The residual hypothesis is a universal upper bound on
    cover cost minus maximum matching budget for each subfamily of dark rows. -/
theorem weighted (sz : ∀ i ∈ F, 2 ≤ (E i).card) (low : Low E F L)
    (cheap : Cheap E F L b c) (h : ∀ z, 0 ≤ c z) (r : Residual E F L b c d) :
    ∃ P ⊆ F, Match E P ∧ ∃ C, (∀ x ∈ F \ P, Hit E C x) ∧
      ∑ v ∈ C, c v ≤ (∑ y ∈ P, b y) + d := by
  classical
  by_cases hn : F.Nonempty
  case neg =>
    have e := not_nonempty_iff_eq_empty.mp hn
    obtain ⟨P,i,p,C,hit,cost⟩ := r F Subset.rfl (by simp [e])
    exact ⟨P,i,p,C,fun x g => hit x (mem_sdiff.mp g).1,cost⟩
  obtain ⟨x,g⟩ := hn
  obtain ⟨v,_⟩ := card_pos.mp (show 0 < (E x).card by have := sz _ g;omega)
  have : Nonempty β := ⟨v⟩
  obtain ⟨B,s,a,p,sep⟩ := pair_rows low
  obtain ⟨P,i,m,first,second⟩ := optimize E F B b s
  obtain ⟨Q,q,mq,eq,hit,next⟩ :=
    p.block s sz inter_subset_right (m.sub inter_subset_left) first
  let A := pay E a Q
  let X := (F \ B).filter (fun y => ¬Hit E A y)
  have sub : X ⊆ F \ B := filter_subset _ _
  have f : X ⊆ F := sub.trans sdiff_subset
  have se : Separate E X L := fun i f j g => sep i (sub f) j (sub g)
  obtain ⟨R,j,mr,C,cov,cost⟩ := peel sz cheap h r f se
  have ok : ∀ x ∈ R, Clear E Q x :=
    fun y u => next _ (sub (j u)) (mem_filter.mp (j u)).2
  have dis : Disjoint Q R :=
    disjoint_left.mpr fun _ w t => (mem_sdiff.mp (sub (j t))).2 (q w)
  have ident : (Q ∪ R) ∩ B = Q := by
    ext y
    constructor
    · intro t
      obtain ⟨u,l⟩ := mem_inter.mp t
      exact (mem_union.mp u).resolve_right (fun k => (mem_sdiff.mp (sub (j k))).2 l)
    · exact fun yq => mem_inter.mpr ⟨mem_union_left _ yq,q yq⟩
  have bound := second (Q ∪ R) (union_subset (q.trans s) (j.trans f)) (mq.glue mr ok)
    (by rw [ident,eq])
  refine ⟨P,i,m,A ∪ C,?_,?_⟩
  · intro y t
    obtain ⟨u,n⟩ := mem_sdiff.mp t
    by_cases w : Hit E A y
    · obtain ⟨z,o,l⟩ := w
      exact ⟨z,o,mem_union_left _ l⟩
    have nb : y ∉ B := fun l => w (hit _ (mem_sdiff.mpr ⟨l,fun k => n (mem_inter.mp k).1⟩))
    obtain ⟨z,o,l⟩ := cov y (mem_filter.mpr ⟨mem_sdiff.mpr ⟨u,nb⟩,w⟩)
    exact ⟨z,o,mem_union_right _ l⟩
  · have le := (union_bound h A C).trans (add_le_add (p.price s cheap h q) cost)
    rw [← add_assoc,← sum_union dis] at le
    exact le.trans (add_le_add_left bound d)

end Sauer.Light
