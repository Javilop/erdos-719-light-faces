import LightMove

set_option autoImplicit false
open Finset
namespace Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {F X B P Q R : Finset α} {x y z : α} {v : β} {C : Finset β}

variable {L : β → Prop} {a : α → β}

omit [DecidableEq α] in
theorem self_paid (sz : ∀ i ∈ F, 2 ≤ (E i).card) (i : Q ⊆ F)
    (a : α → β) (q : x ∈ Q) : Hit E (pay E a Q) x := by
  obtain ⟨v,u⟩ := card_pos.mp
    (show 0 < ((E x).erase (a x)).card from by
      have := sz x (i q)
      have := pred_card_le_card_erase (s := E x) (a := a x)
      omega)
  exact ⟨v,(mem_erase.mp u).2,mem_biUnion.mpr ⟨x,q,u⟩⟩

theorem Paired.block (p : Paired E F B L a) (s : B ⊆ F)
    (sz : ∀ i ∈ F, 2 ≤ (E i).card) (r : P ⊆ B)
    (m : Match E P) (top : ∀ R ⊆ B, Match E R → R.card ≤ P.card) :
    ∃ Q ⊆ B, Match E Q ∧ Q.card = P.card ∧
      (∀ x ∈ B \ P, Hit E (pay E a Q) x) ∧
      ∀ x ∈ F \ B, ¬Hit E (pay E a Q) x → Clear E Q x := by
  classical
  let G := B.powerset.filter (fun R => Match E R ∧ Marked P a R ∧ R.card = P.card)
  have st : Marked P a P := fun _ h => mem_image_of_mem a h
  have hn : G.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr r,m,st,rfl⟩⟩
  obtain ⟨Q,q,best⟩ := exists_max_image G (fun R => (R \ P).card) hn
  obtain ⟨i,pq,mark,eq⟩ := mem_filter.mp q
  have j := mem_powerset.mp i
  refine ⟨Q,j,pq,eq,?_,?_⟩
  · intro x x0
    obtain ⟨b,n⟩ := mem_sdiff.mp x0
    by_contra miss
    have o : x ∉ Q := fun h => miss (self_paid sz (j.trans s) a h)
    have safe : Clear E Q x := by
      intro y yq v hx hy
      obtain ⟨T,ts,mt,at',te,g⟩ := p.swap s j r pq mark (s b) n miss o yq hx hy
      exact g.not_ge (best _ (mem_filter.mpr ⟨mem_powerset.mpr ts,mt,at',te.trans eq⟩))
    have := top _ (insert_subset b j) (pq.push safe)
    rw [card_insert_of_notMem o,eq] at this
    omega
  · intro x x0 miss y yq v hx hy
    obtain ⟨f,n⟩ := mem_sdiff.mp x0
    exact n (p.only j f miss yq hx hy).2.1

end Sauer.Light
