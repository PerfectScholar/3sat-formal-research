import ResidualTwoPinChoiceStructuralSelectors

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2700000

private def onCopy (name : Position → Nat) (i : Axis) (n : Nat) : Prop :=
  ∃ s : Slot,n = name (i,s)

private theorem seed_exact (name : Position → Nat) {s : Selectors}
    (matched : ∀ i : Axis,(pairNames (pairAt s i)).Perm (pairNames (pairAt (namesOf name) i)))
    (i : Axis) (n : Nat) :
    n ∈ pairNames (pairAt s i) ↔ n = name (i,.left) ∨ n = name (i,.right) := by
  rw [(matched i).mem_iff]
  fin_cases i <;> simp [pairAt,pairNames,namesOf]

private theorem row_copy {f : Sources} {name : Position → Nat} {i : Axis}
    {r : Clause Nat} (used : r ∈ labelledCopy f name i) {l : Literal Nat} (here : l ∈ r) :
    onCopy name i l.1 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp here
  exact ⟨x.1,rfl⟩

private theorem copy_same {name : Position → Nat} (inj : Function.Injective name)
    {i j : Axis} {n : Nat} (one : onCopy name i n) (two : onCopy name j n) : i = j := by
  obtain ⟨s,first⟩ := one
  obtain ⟨t,second⟩ := two
  exact congrArg Prod.fst (inj (first.symm.trans second))

private theorem growing_contains (f : CNF Nat) (ns : List Nat) : ns ⊆ grow (f,ns) :=
  fun _ h => mem_grow.mpr (.inl h)

private theorem growing_adds {f : CNF Nat} {ns : List Nat} {r : Clause Nat}
    (used : r ∈ f) {l : Literal Nat} (start : l ∈ r) (inside : l.1 ∈ ns)
    {x : Literal Nat} (next : x ∈ r) : x.1 ∈ grow (f,ns) := by
  exact mem_grow.mpr (.inr ⟨r,used,List.any_eq_true.mpr ⟨l,start,List.contains_iff_mem.mpr inside⟩,
    x.2,next⟩)

private theorem grow_onCopy {f : Sources} {name : Position → Nat} {body : CNF Nat}
    (perm : body.Perm (labelledBody f name)) (inj : Function.Injective name)
    {i : Axis} {ns : List Nat} (inside : ∀ n ∈ ns,onCopy name i n)
    {n : Nat} (used : n ∈ grow (body,ns)) : onCopy name i n := by
  rcases mem_grow.mp used with known | ⟨r,inBody,hit,b,present⟩
  · exact inside n known
  · obtain ⟨j,inCopy⟩ := labelledBody_member (perm.mem_iff.mp inBody)
    obtain ⟨l,member,joins⟩ := List.any_eq_true.mp hit
    have step := copy_same inj (inside _ (List.contains_iff_mem.mp joins)) (row_copy inCopy member)
    subst j
    exact row_copy inCopy present

private theorem reach_onCopy {f : Sources} {name : Position → Nat} {body : CNF Nat}
    (perm : body.Perm (labelledBody f name)) (inj : Function.Injective name)
    {s : Selectors} (matched : ∀ i : Axis,(pairNames (pairAt s i)).Perm (pairNames (pairAt (namesOf name) i)))
    (i : Axis) (n : Nat) (used : n ∈ reach body (pairAt s i)) : onCopy name i n := by
  have starts : ∀ n ∈ pairNames (pairAt s i),onCopy name i n := by
    intro x selected
    rcases (seed_exact name matched i x).mp selected with h | h
    · exact ⟨.left,h⟩
    · exact ⟨.right,h⟩
  exact grow_onCopy perm inj (fun _ h =>
    grow_onCopy perm inj (fun _ h' => grow_onCopy perm inj starts h') h) used

private theorem numbered_axis_member {f : Sources} {name : Position → Nat} {i : Axis} {r : Clause Nat}
    (hit : r ∈ labelledCopy f name i) : r ∈ labelledBody f name := by
  simp only [labelledBody,List.append_assoc,List.mem_append]
  fin_cases i
  · exact .inl hit
  · exact .inr (.inl hit)
  · exact .inr (.inr hit)

private theorem reach_covers_copy {f : Sources} {name : Position → Nat} {body : CNF Nat}
    (perm : body.Perm (labelledBody f name)) {s : Selectors}
    (matched : ∀ i : Axis,(pairNames (pairAt s i)).Perm (pairNames (pairAt (namesOf name) i)))
    (i : Axis) {r : Clause Nat} (used : r ∈ labelledCopy f name i) :
    inScope (reach body (pairAt s i)) r = true := by
  obtain ⟨unlabelled,src,rfl⟩ := List.mem_map.mp used
  obtain ⟨p,inSource,emitted⟩ := List.mem_flatMap.mp src
  let g0 : Clause Slot := [(.left,false),(.right,false),(.head p.2,true)]
  let g1 : Clause Slot := [(.head p.2,false),wire (read p.1 0),(.tail p.2,true)]
  let g2 : Clause Slot := [(.tail p.2,false),wire (read p.1 1),wire (read p.1 2)]
  let tag := fun t : Slot => name (i,t)
  have make (r : Clause Slot) (h : r ∈ gadget p.1 p.2) : r.relabel tag ∈ body :=
    perm.mem_iff.mpr (numbered_axis_member (f := f) (i := i) (name := name)
      (List.mem_map.mpr ⟨r,List.mem_flatMap.mpr ⟨p,inSource,h⟩,rfl⟩))
  let initial := pairNames (pairAt s i)
  let one := grow (body,initial)
  let two := grow (body,one)
  let three := grow (body,two)
  have left : name (i,.left) ∈ initial := (seed_exact name matched i _).mpr (.inl rfl)
  have pass1 : ∀ l ∈ g0.relabel tag,l.1 ∈ one := by
    intro l atTop
    exact growing_adds (make g0 (by simp [g0,gadget])) (l := (name (i,.left),false))
      List.mem_cons_self left atTop
  have head : name (i,.head p.2) ∈ one :=
    pass1 (name (i,.head p.2),true) (by simp [g0,tag,Clause.relabel])
  have pass2 : ∀ l ∈ g1.relabel tag,l.1 ∈ two := by
    intro l atMid
    exact growing_adds (make g1 (by simp [g1,gadget])) (l := (name (i,.head p.2),false))
      List.mem_cons_self head atMid
  have tail : name (i,.tail p.2) ∈ two :=
    pass2 (name (i,.tail p.2),true) (by simp [g1,tag,Clause.relabel])
  have pass3 : ∀ l ∈ g2.relabel tag,l.1 ∈ three := by
    intro l atEnd
    exact growing_adds (make g2 (by simp [g2,gadget])) (l := (name (i,.tail p.2),false))
      List.mem_cons_self tail atEnd
  apply List.all_eq_true.mpr
  intro l member
  apply List.contains_iff_mem.mpr
  change l.1 ∈ three
  simp only [gadget,List.mem_cons,List.not_mem_nil,or_false] at emitted
  rcases emitted with rfl | rfl | rfl
  · exact growing_contains body two (growing_contains body one (pass1 l member))
  · exact growing_contains body two (pass2 l member)
  · exact pass3 l member

theorem labelled_layout {f : Sources} {name : Position → Nat} {g : CNF Nat}
    (perm : (payload g).Perm (labelledBody f name)) (inj : Function.Injective name)
    {s : Selectors} (matched : ∀ i : Axis,(pairNames (pairAt s i)).Perm (pairNames (pairAt (namesOf name) i))) :
    goodLayout (buildLayout (payload g,s)) = true := by
  have all (r : Clause Nat) (used : r ∈ payload g) :
      ∃ i : Axis,inScope (reach (payload g) (pairAt s i)) r = true := by
    obtain ⟨i,on⟩ := labelledBody_member (perm.mem_iff.mp used)
    exact ⟨i,reach_covers_copy perm matched i on⟩
  have coverage : covers (buildLayout (payload g,s)) = true := by
    apply List.all_eq_true.mpr
    intro r used
    obtain ⟨i,scope⟩ := all r used
    apply Bool.or_eq_true_iff.mpr
    fin_cases i
    · exact .inl scope
    · exact .inr (Bool.or_eq_true_iff.mpr (.inl scope))
    · exact .inr (Bool.or_eq_true_iff.mpr (.inr scope))
  have holds (i : Axis) : hasSelectors (pairAt s i) (reach (payload g) (pairAt s i)) = true := by
    have inside (n : Nat) (used : n ∈ pairNames (pairAt s i)) : n ∈ reach (payload g) (pairAt s i) :=
      growing_contains _ _ (growing_contains _ _ (growing_contains _ _ used))
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (inside _ List.mem_cons_self),
      List.contains_iff_mem.mpr (inside _ (by simp [pairNames]))⟩
  have apart (i j : Axis) (known : i ≠ j) :
      separated (reach (payload g) (pairAt s i)) (reach (payload g) (pairAt s j)) = true := by
    apply (separated_exact ..).mpr
    intro n x y
    exact known (copy_same inj (reach_onCopy perm inj matched i n x) (reach_onCopy perm inj matched j n y))
  have hx := holds 0
  have hy := holds 1
  have hz := holds 2
  have xy := apart 0 1 (by decide)
  have xz := apart 0 2 (by decide)
  have yz := apart 1 2 (by decide)
  exact Bool.and_eq_true_iff.mpr ⟨coverage,Bool.and_eq_true_iff.mpr
    ⟨payload_off g,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hx,Bool.and_eq_true_iff.mpr ⟨hy,hz⟩⟩,
        Bool.and_eq_true_iff.mpr ⟨xy,Bool.and_eq_true_iff.mpr ⟨xz,yz⟩⟩⟩⟩⟩

theorem discover_reaches_labelled {f : Sources} {name : Position → Nat} {g : CNF Nat}
    (perm : g.Perm (labelledImage f name)) (inj : Function.Injective name) :
    (discover g).isSome = true := by
  obtain ⟨switches,payload⟩ := labelled_split perm
  obtain ⟨s,found,matched⟩ := readSelectors_labelled inj switches
  have before : rawLayout g = some (buildLayout (Structural.payload g,s)) := by
    simp only [rawLayout,found,Option.map_some]
  have check : layoutTest (g,buildLayout (Structural.payload g,s)) = true := Bool.and_eq_true_iff.mpr
    ⟨switch_recovered matched switches,labelled_layout payload inj matched⟩
  rw [discover_reaches before check]
  rfl

theorem discover_reaches_renamed {f : Sources} {g : CNF Nat} {rename : Nat → Nat}
    (inj : Function.Injective rename) (perm : g.Perm ((Copies.compile f).relabel rename)) :
    (discover g).isSome = true := by
  have eq : labelledImage f (rename ∘ visit) = (Copies.compile f).relabel rename := by
    rw [labelledImage_exact,compile_exact]
    unfold CNF.relabel
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    unfold Clause.relabel
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨_,_⟩ _
    rfl
  rw [← eq] at perm
  exact discover_reaches_labelled perm (inj.comp visit_inj)

theorem labelled_restrict_payload {f : Sources} {name : Position → Nat} {body : CNF Nat}
    (perm : body.Perm (labelledBody f name)) (inj : Function.Injective name)
    {s : Selectors} (matched : ∀ i : Axis,(pairNames (pairAt s i)).Perm (pairNames (pairAt (namesOf name) i)))
    (i : Axis) :
    (supported body (reach body (pairAt s i))).Perm (labelledCopy f name i) := by
  let own := reach body (pairAt s i)
  have chosen (j : Axis) : (labelledCopy f name j).filter (inScope own) =
      if i = j then labelledCopy f name j else [] := by
    by_cases same : i = j
    · subst j
      rw [ite_eq_left rfl,List.filter_eq_self]
      exact fun _ used => reach_covers_copy perm matched i used
    · rw [ite_eq_right same]
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r used
      obtain ⟨localRow,inside⟩ := List.mem_filter.mp used
      have nonempty : r ≠ [] := by
        obtain ⟨old,found,rfl⟩ := List.mem_map.mp localRow
        obtain ⟨_,_,h⟩ := List.mem_flatMap.mp found
        simp only [gadget,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> simp [Clause.relabel]
      obtain ⟨l,member⟩ : ∃ l,l ∈ r := by
        cases r with
        | nil => contradiction
        | cons l _ => exact ⟨l,List.mem_cons_self⟩
      have atI : l.1 ∈ own := List.contains_iff_mem.mp ((inScope_exact ..).mp inside l member)
      exact same (copy_same inj (reach_onCopy perm inj matched i _ atI) (row_copy localRow member))
  have reassembled : (labelledBody f name).filter (inScope own) = labelledCopy f name i := by
    have indices : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    have n01 : (0 : Axis) ≠ 1 := by decide
    have n02 : (0 : Axis) ≠ 2 := by decide
    have n12 : (1 : Axis) ≠ 2 := by decide
    rcases indices with rfl | rfl | rfl <;>
      simp only [labelledBody,List.filter_append,chosen,n01,n02,n12,n01.symm,n02.symm,n12.symm,
        eq_self,ite_true,ite_false,List.append_nil,List.nil_append]
  have checked := perm.filter (inScope own)
  rw [reassembled] at checked
  exact checked

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural
