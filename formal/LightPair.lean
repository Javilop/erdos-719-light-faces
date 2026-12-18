import Base

set_option autoImplicit false
open Finset
namespace Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {F X B P Q R : Finset α} {x y z : α} {v : β} {C : Finset β}

/-- Rows are indexed, with incidence lists E. -/
def Match (E : α → Finset β) (P : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, ∀ v ∈ E x, v ∈ E y → x = y

def Hit (E : α → Finset β) (C : Finset β) (x : α) : Prop :=
  ∃ v ∈ E x, v ∈ C

def Clear (E : α → Finset β) (Q : Finset α) (x : α) : Prop :=
  ∀ y ∈ Q, ∀ v ∈ E x, v ∉ E y

omit [DecidableEq α] [DecidableEq β] in
theorem Match.sub (h : Match E P) (i : Q ⊆ P) : Match E Q :=
  fun _ x _ y => h _ (i x) _ (i y)

omit [DecidableEq β] in
theorem Match.push (h : Match E Q) (t : Clear E Q x) :
    Match E (insert x Q) := by
  intro i hi j hj v u w
  rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
  · rfl
  · exact (t _ b v u w).elim
  · exact (t _ a v w u).elim
  · exact h _ a _ b v u w

omit [DecidableEq β] in
theorem Match.glue (h : Match E P) (t : Match E Q) (ok : ∀ x ∈ Q, Clear E P x) :
    Match E (P ∪ Q) := by
  intro i hi j hj v u w
  rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with g|g
  · exact h _ a _ g v u w
  · exact (ok _ g _ a v w u).elim
  · exact (ok _ a _ g v u w).elim
  · exact t _ a _ g v u w

/-- Two incident rows exhaust the full list at v. -/
def ExactPair (E : α → Finset β) (F : Finset α) (x y : α) (v : β) : Prop :=
  x ≠ y ∧ v ∈ E x ∧ v ∈ E y ∧ ∀ z ∈ F, v ∈ E z → z = x ∨ z = y

omit [DecidableEq α] [DecidableEq β] in
theorem ExactPair.symm (p : ExactPair E F x y v) : ExactPair E F y x v :=
  ⟨p.1.symm,p.2.2.1,p.2.1,fun _ z h => (p.2.2.2 _ z h).symm⟩

/-- Pair the rows before optimizing the packing. -/
def Paired (E : α → Finset β) (F B : Finset α) (L : β → Prop) (a : α → β) : Prop :=
  ∀ x ∈ B, L (a x) ∧ ∃ y ∈ B, ExactPair E F x y (a x) ∧ a x = a y

variable {L : β → Prop} {a : α → β}

omit [DecidableEq β] in
theorem Paired.extend (p : Paired E F B L a) (u : x ∉ B) (w : y ∉ B)
    (e : ExactPair E F x y v) (l : L v) :
    ∃ a', Paired E F (insert x (insert y B)) L a' := by
  let a' : α → β := fun z => if z ∈ B then a z else v
  have f : a' x = v := if_neg u
  have g : a' y = v := if_neg w
  refine ⟨a',?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|t
  · rw [f]
    exact ⟨l,y,by simp,e,g.symm⟩
  rcases mem_insert.mp t with rfl|z
  · rw [g]
    exact ⟨l,x,by simp,e.symm,f.symm⟩
  obtain ⟨good,j,jb,pj,eq⟩ := p i z
  have f' : a' i = a i := if_pos z
  rw [f']
  exact ⟨good,j,by simp [jb],pj,by simp [a',jb,eq]⟩

def Separate (E : α → Finset β) (X : Finset α) (L : β → Prop) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ v, L v → v ∈ E x → v ∈ E y → x = y

/-- All available columns have degree at most two. -/
def Low (E : α → Finset β) (F : Finset α) (L : β → Prop) : Prop :=
  ∀ v, L v → (F.filter fun x => v ∈ E x).card ≤ 2

omit [DecidableEq α] in
theorem Low.pair (low : Low E F L) (i : x ∈ F) (j : y ∈ F)
    (l : L v) (u : v ∈ E x) (t : v ∈ E y) (ne : x ≠ y) : ExactPair E F x y v := by
  classical
  refine ⟨ne,u,t,?_⟩
  intro z k r
  by_contra! h
  have ss : ({z,x,y} : Finset α) ⊆ F.filter (fun a => v ∈ E a) :=
    insert_subset (mem_filter.mpr ⟨k,r⟩) (insert_subset (mem_filter.mpr ⟨i,u⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨j,t⟩)))
  have a2 := (card_le_card ss).trans (low v l)
  simp [ne,h.1,h.2] at a2

theorem pair_rows [Nonempty β] (low : Low E F L) :
    ∃ B ⊆ F, ∃ a : α → β, Paired E F B L a ∧ Separate E (F \ B) L := by
  classical
  let G := F.powerset.filter fun S => ∃ a, Paired E F S L a
  obtain ⟨v⟩ := ‹Nonempty β›
  have z : G.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),fun _ => v,by simp [Paired]⟩⟩
  obtain ⟨B,h,best⟩ := exists_max_image G Finset.card z
  obtain ⟨q,a,p⟩ := mem_filter.mp h
  have s := mem_powerset.mp q
  refine ⟨B,s,a,p,?_⟩
  intro x i y j w l u t
  by_contra ne
  obtain ⟨f,n⟩ := mem_sdiff.mp i
  obtain ⟨g,m⟩ := mem_sdiff.mp j
  have h' := p.extend n m (low.pair f g l u t ne) l
  have a' := best (insert x (insert y B))
    (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset f (insert_subset g s)),h'⟩)
  rw [card_insert_of_notMem (by simp [ne,n]),card_insert_of_notMem m] at a'
  omega

end Sauer.Light
