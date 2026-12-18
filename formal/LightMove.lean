import LightPair

set_option autoImplicit false
open Finset
namespace Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {F X B P Q R : Finset α} {x y z : α} {v : β} {C : Finset β}

variable {L : β → Prop} {a : α → β}

def Marked (P : Finset α) (a : α → β) (Q : Finset α) : Prop :=
  ∀ y ∈ Q, a y ∈ P.image a

def pay (E : α → Finset β) (a : α → β) (Q : Finset α) :=
  Q.biUnion (fun x => (E x).erase (a x))

omit [DecidableEq α] [DecidableEq β] in
theorem Paired.inside (p : Paired E F B L a) (i : y ∈ B) : a y ∈ E y := by
  obtain ⟨_,_,_,h,_⟩ := p y i
  exact h.2.1

omit [DecidableEq α] [DecidableEq β] in
theorem Paired.confined (p : Paired E F B L a) (i : y ∈ B)
    (j : x ∈ F) (e : a y ∈ E x) : x ∈ B ∧ a x = a y := by
  obtain ⟨_,z,k,h,t⟩ := p y i
  rcases h.2.2.2 x j e with rfl|rfl
  · exact ⟨i,rfl⟩
  · exact ⟨k,t.symm⟩

omit [DecidableEq α] in
theorem Paired.only (p : Paired E F B L a) (i : Q ⊆ B)
    (f : x ∈ F) (u : ¬Hit E (pay E a Q) x) (q : y ∈ Q)
    (w : v ∈ E x) (t : v ∈ E y) : a y = v ∧ x ∈ B ∧ a x = a y := by
  have e : v = a y := by
    by_contra n
    exact u ⟨v,w,mem_biUnion.mpr ⟨y,q,mem_erase.mpr ⟨n,t⟩⟩⟩
  exact ⟨e.symm,p.confined (i q) f (e ▸ w)⟩

theorem Paired.swap (p : Paired E F B L a) (s : B ⊆ F) (i : Q ⊆ B)
    (r : P ⊆ B) (m : Match E Q) (j : Marked P a Q)
    (f : x ∈ F) (n : x ∉ P) (u : ¬Hit E (pay E a Q) x) (o : x ∉ Q)
    (q : y ∈ Q) (w : v ∈ E x) (t : v ∈ E y) :
    ∃ R ⊆ B, Match E R ∧ Marked P a R ∧ R.card = Q.card ∧
      (Q \ P).card < (R \ P).card := by
  obtain ⟨e,b,e'⟩ := p.only i f u q w t
  obtain ⟨z,zp,ze⟩ := mem_image.mp (j y q)
  have yp : y ∈ P := by
    obtain ⟨_,l,_,h,_⟩ := p y (i q)
    rcases h.2.2.2 x f (e.symm ▸ w) with eq|eq
    · exact (o (eq ▸ q)).elim
    have zv : a y ∈ E z := ze ▸ p.inside (r zp)
    rcases h.2.2.2 z (s (r zp)) zv with yz|xl
    · exact yz ▸ zp
    · exact (n (xl.trans eq.symm ▸ zp)).elim
  have ok : Clear E (Q.erase y) x := by
    intro l hl z h r'
    obtain ⟨ln,lq⟩ := mem_erase.mp hl
    have g := (p.only i f u lq h r').2.2.symm.trans e'
    exact ln (m l lq y q _ (p.inside (i lq)) (g.symm ▸ p.inside (i q)))
  have sub := erase_subset y Q
  refine ⟨insert x (Q.erase y),insert_subset b (sub.trans i),(m.sub sub).push ok,?_,?_,?_⟩
  · intro l h
    rcases mem_insert.mp h with rfl|h'
    · exact mem_image.mpr ⟨y,yp,e'.symm⟩
    · exact j l (sub h')
  · rw [card_insert_of_notMem (fun a' => o (sub a')),card_erase_of_mem q]
    have := card_pos.mpr (show Q.Nonempty from ⟨y,q⟩)
    omega
  · apply card_lt_card
    refine ⟨?_,?_⟩
    · intro l h
      obtain ⟨lq,lp⟩ := mem_sdiff.mp h
      have ne : l ≠ y := fun eq => lp (eq.symm ▸ yp)
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,lq⟩),lp⟩
    · intro ss
      exact o (mem_sdiff.mp (ss (mem_sdiff.mpr ⟨mem_insert_self _ _,n⟩))).1

end Sauer.Light
