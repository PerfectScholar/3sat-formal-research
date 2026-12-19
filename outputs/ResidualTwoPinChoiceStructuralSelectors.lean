import ResidualTwoPinChoiceStructuralDiscovery

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (sameClauses sameClauses_of_same_rows)

set_option maxRecDepth 8500
set_option maxHeartbeats 2450000

def pairAt (s : Selectors) (i : Axis) : Pair :=
  if i = 0 then s.1 else if i = 1 then s.2.1 else s.2.2

def namesOf (name : Position → Nat) : Selectors :=
  ((name (0,.left),name (0,.right)),
    (name (1,.left),name (1,.right)),(name (2,.left),name (2,.right)))

def labelledCopy (f : Sources) (name : Position → Nat) (i : Axis) : CNF Nat :=
  (localRows (source f i)).relabel (fun s => name (i,s))

def labelledBody (f : Sources) (name : Position → Nat) : CNF Nat :=
  labelledCopy f name 0 ++ labelledCopy f name 1 ++ labelledCopy f name 2

def labelledImage (f : Sources) (name : Position → Nat) : CNF Nat :=
  switchesOf (namesOf name) ++ labelledBody f name

theorem labelledImage_exact (f : Sources) (name : Position → Nat) :
    labelledImage f name = (Copies.network f).relabel name := by
  unfold labelledImage Copies.network CNF.relabel
  rw [List.map_append,List.map_flatMap]
  have switchEq : switchesOf (namesOf name) = switches.map (Clause.relabel name) := by
    simp only [switchesOf,namesOf,pairNames,switches,switchRow,sides,
      List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil]
    rfl
  rw [switchEq]
  have lift (i : Axis) :
      Clause.relabel (fun s => name (i,s)) = Clause.relabel name ∘ Clause.relabel (location i) := by
    funext r
    unfold Function.comp Clause.relabel
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨v,b⟩ _
    rfl
  simp [axes,labelledBody,labelledCopy,CNF.relabel,List.append_assoc,lift]

theorem switchesOf_rows (s : Selectors) (r : Clause Nat) :
    r ∈ switchesOf s ↔ ∃ x ∈ pairNames s.1, ∃ y ∈ pairNames s.2.1,
      ∃ z ∈ pairNames s.2.2, r = [(x,true),(y,true),(z,true)] := by
  unfold switchesOf
  simp only [List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,rfl⟩
    exact ⟨x,hx,y,hy,z,hz,rfl⟩
  · rintro ⟨x,hx,y,hy,z,hz,rfl⟩
    exact ⟨x,hx,y,hy,z,hz,rfl⟩

theorem labelledBody_member {f : Sources} {name : Position → Nat} {r : Clause Nat}
    (used : r ∈ labelledBody f name) : ∃ i : Axis,r ∈ labelledCopy f name i := by
  simp only [labelledBody,List.append_assoc,List.mem_append] at used
  rcases used with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

private theorem labelledCopy_negative {f : Sources} {name : Position → Nat}
    {i : Axis} {r : Clause Nat} (used : r ∈ labelledCopy f name i) : positive r = false := by
  obtain ⟨unlabelled,inLocal,rfl⟩ := List.mem_map.mp used
  obtain ⟨p,_,emitted⟩ := List.mem_flatMap.mp inLocal
  simp only [gadget,List.mem_cons,List.not_mem_nil,or_false] at emitted
  rcases emitted with rfl | rfl | rfl <;> rfl

theorem labelled_split {f : Sources} {name : Position → Nat} {g : CNF Nat}
    (perm : g.Perm (labelledImage f name)) :
    (switchRows g).Perm (switchesOf (namesOf name)) ∧ (payload g).Perm (labelledBody f name) := by
  have gate (r : Clause Nat) (used : r ∈ switchesOf (namesOf name)) : positive r = true := by
    obtain ⟨x,_,y,_,z,_,rfl⟩ := (switchesOf_rows ..).mp used
    rfl
  have body (r : Clause Nat) (used : r ∈ labelledBody f name) : positive r = false := by
    obtain ⟨i,h⟩ := labelledBody_member used
    exact labelledCopy_negative h
  have gates : switchRows (labelledImage f name) = switchesOf (namesOf name) := by
    unfold switchRows labelledImage
    rw [List.filter_append,List.filter_eq_self.mpr gate]
    have off : (labelledBody f name).filter positive = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r present
      obtain ⟨used,test⟩ := List.mem_filter.mp present
      exact Bool.false_ne_true ((body r used).symm.trans test)
    rw [off,List.append_nil]
  have rest : payload (labelledImage f name) = labelledBody f name := by
    unfold payload labelledImage
    rw [List.filter_append]
    have off : (switchesOf (namesOf name)).filter (fun r => !positive r) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r present
      obtain ⟨used,test⟩ := List.mem_filter.mp present
      simp only [gate r used,Bool.not_true,Bool.false_eq_true] at test
    rw [off,List.nil_append]
    apply List.filter_eq_self.mpr
    intro r used
    simp only [body r used,Bool.not_false]
  exact ⟨gates ▸ perm.filter positive,rest ▸ perm.filter (fun r => !positive r)⟩

private theorem columns_match {s : Selectors} {g : CNF Nat} (perm : g.Perm (switchesOf s))
    (i : Axis) (n : Nat) : n ∈ column g i.val ↔ n ∈ pairNames (pairAt s i) := by
  constructor
  · intro found
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp found)
    obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := (switchesOf_rows ..).mp (perm.mem_iff.mp used)
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · intro used
    have forRow (x y z) (hx : x ∈ pairNames s.1) (hy : y ∈ pairNames s.2.1)
        (hz : z ∈ pairNames s.2.2) (same : (read [(x,true),(y,true),(z,true)] i.val).1 = n) :
        n ∈ column g i.val := by
      have row : [(x,true),(y,true),(z,true)] ∈ switchesOf s :=
        (switchesOf_rows ..).mpr ⟨x,hx,y,hy,z,hz,rfl⟩
      exact List.mem_dedup.mpr (List.mem_map.mpr ⟨_,perm.mem_iff.mpr row,same⟩)
    fin_cases i
    · exact forRow n _ _ used List.mem_cons_self List.mem_cons_self rfl
    · exact forRow _ n _ List.mem_cons_self used List.mem_cons_self rfl
    · exact forRow _ _ n List.mem_cons_self List.mem_cons_self used rfl

private theorem names_around (name : Position → Nat) (i : Axis) :
    pairAt (namesOf name) i = (name (i,.left),name (i,.right)) := by
  fin_cases i <;> rfl

theorem readSelectors_labelled {name : Position → Nat} (inj : Function.Injective name)
    {g : CNF Nat} (perm : g.Perm (switchesOf (namesOf name))) :
    ∃ s : Selectors, readSelectors g = some s ∧
      ∀ i : Axis, (pairNames (pairAt s i)).Perm (pairNames (pairAt (namesOf name) i)) := by
  have each (i : Axis) : ∃ p : Pair, two (column g i.val) = some p ∧
      (pairNames p).Perm (pairNames (pairAt (namesOf name) i)) := by
    have distinct : (pairNames (pairAt (namesOf name) i)).Nodup := by
      rw [names_around]
      have apart : name (i,.left) ≠ name (i,.right) := by
        intro same
        have mark := congrArg Prod.snd (inj same)
        cases mark
      simp [pairNames,apart]
    have order := (List.perm_ext_iff_of_nodup (List.nodup_dedup _) distinct).mpr (columns_match perm i)
    have forms := List.perm_pair.mp order
    rcases forms with eq | eq
    · exact ⟨pairAt (namesOf name) i,by unfold column; rw [eq]; rfl,.refl _⟩
    · let p := pairAt (namesOf name) i
      exact ⟨(p.2,p.1),by unfold column; rw [eq]; rfl,List.Perm.swap ..⟩
  obtain ⟨x,hx,px⟩ := each 0
  obtain ⟨y,hy,py⟩ := each 1
  obtain ⟨z,hz,pz⟩ := each 2
  refine ⟨(x,y,z),?_,?_⟩
  · unfold readSelectors
    simp only [show two (column g 0) = some x from hx,show two (column g 1) = some y from hy,
      show two (column g 2) = some z from hz]
    rfl
  · intro i
    fin_cases i
    · exact px
    · exact py
    · exact pz

theorem switch_recovered {s t : Selectors}
    (same : ∀ i : Axis,(pairNames (pairAt s i)).Perm (pairNames (pairAt t i))) {g : CNF Nat}
    (perm : g.Perm (switchesOf t)) : sameClauses (g,switchesOf s) = true := by
  apply sameClauses_of_same_rows
  intro r
  rw [perm.mem_iff,switchesOf_rows,switchesOf_rows]
  have a : ∀ n : Nat, n ∈ pairNames s.1 ↔ n ∈ pairNames t.1 := fun _ => (same 0).mem_iff
  have b : ∀ n : Nat, n ∈ pairNames s.2.1 ↔ n ∈ pairNames t.2.1 := fun _ => (same 1).mem_iff
  have c : ∀ n : Nat, n ∈ pairNames s.2.2 ↔ n ∈ pairNames t.2.2 := fun _ => (same 2).mem_iff
  simp only [a,b,c]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural
