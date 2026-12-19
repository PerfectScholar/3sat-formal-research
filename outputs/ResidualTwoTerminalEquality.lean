import ResidualTwoTerminalNative

/-! Name-independent recognition of bounded regions with an exact equality boundary. -/
namespace CanonicalResidual.TwoTerminal

open Cslib.Logic.PL Cslib.Complexity

def endpointPairs (names : Names) : List Ends :=
  names.flatMap fun x => names.map fun y => (x,y)

def allRegions (k : Nat) (f : CNF Nat) : List Region :=
  (endpointPairs f.distinctVars).flatMap fun ends =>
    (ConsequenceClosure.shortWords f.distinctVars k).map fun inside => (ends,inside)

theorem allRegions_length (k : Nat) (f : CNF Nat) :
    (allRegions k f).length = f.numVars ^ 2 * (ConsequenceClosure.shortWords f.distinctVars k).length := by
  simp [allRegions,endpointPairs,List.length_flatMap,List.map_const',CNF.length_distinctVars,pow_two]

theorem mem_allRegions {k : Nat} {f : CNF Nat} {q : Region} :
    q ∈ allRegions k f ↔ q.1.1 ∈ f.distinctVars ∧ q.1.2 ∈ f.distinctVars ∧
      q.2.length ≤ k ∧ q.2 ⊆ f.distinctVars := by
  obtain ⟨⟨x,y⟩,inside⟩ := q
  have ends : (x,y) ∈ endpointPairs f.distinctVars ↔ x ∈ f.distinctVars ∧ y ∈ f.distinctVars := by
    simp [endpointPairs,List.mem_flatMap,List.mem_map]
  constructor
  · intro h
    obtain ⟨e,he,used⟩ := List.mem_flatMap.mp h
    obtain ⟨vs,hv,eq⟩ := List.mem_map.mp used
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(ends.mp he).1,(ends.mp he).2,ConsequenceClosure.mem_shortWords.mp hv⟩
  · rintro ⟨l,r,sz,sub⟩
    exact List.mem_flatMap.mpr ⟨(x,y),ends.mpr ⟨l,r⟩,
      List.mem_map.mpr ⟨inside,ConsequenceClosure.mem_shortWords.mpr ⟨sz,sub⟩,rfl⟩⟩

def equalityRows (border : Ends) : CNF Nat :=
  [forbidden border (false,true),forbidden border (true,false)]

def ExactEquality (f : CNF Nat) (q : Region) : Prop :=
  ∀ a b : Bool, (∃ σ : Nat → Bool, (localRows f q.2).eval σ = true ∧
    σ q.1.1 = a ∧ σ q.1.2 = b) ↔ a = b

theorem specification_with_ports {f : CNF Nat} {q : Region} (different : q.1.1 ≠ q.1.2)
    (a b : Bool) : (specification f q.1 q.2 a b).Satisfiable ↔
      ∃ σ : Nat → Bool, (localRows f q.2).eval σ = true ∧ σ q.1.1 = a ∧ σ q.1.2 = b := by
  constructor
  · rintro ⟨w,model⟩
    unfold specification at model
    rw [CNF.eval_restrict,CNF.eval_restrict] at model
    refine ⟨Function.update (Function.update w q.1.2 b) q.1.1 a,model,by simp,?_⟩
    simp [Function.update_of_ne different.symm]
  · rintro ⟨σ,model,left,right⟩
    refine ⟨σ,?_⟩
    unfold specification
    rw [CNF.eval_restrict,CNF.eval_restrict,← left,← right,Function.update_eq_self,Function.update_eq_self]
    exact model

theorem summary_eq_equalityRows {f : CNF Nat} {k : Nat} {q : Region}
    (ok : Allowed f k q.1 q.2) : summary k f q.1 q.2 = equalityRows q.1 ↔ ExactEquality f q := by
  have test (a b : Bool) : Probe.scan k (specification f q.1 q.2 a b) = false ↔
      ∃ σ : Nat → Bool, (localRows f q.2).eval σ = true ∧ σ q.1.1 = a ∧ σ q.1.2 = b :=
    (scan_false_iff_sat (specification_small ok a b)).trans (specification_with_ports ok.1 a b)
  have phase (a b : Bool) : forbidden q.1 (a,b) ∈ summary k f q.1 q.2 ↔
      Probe.scan k (specification f q.1 q.2 a b) = true := by
    constructor
    · intro h
      obtain ⟨⟨s,t⟩,which,eq⟩ := List.mem_map.mp h
      simp only [forbidden,List.cons.injEq,Prod.mk.injEq,true_and,and_true] at eq
      have left : s = a := by simpa using congrArg Bool.not eq.1
      have right : t = b := by simpa using congrArg Bool.not eq.2
      subst s t
      exact (List.mem_filter.mp which).2
    · intro h
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete a b,h⟩)
  constructor
  · intro eq a b
    have read := phase a b
    rw [eq] at read
    rw [← test]
    cases h : Probe.scan k (specification f q.1 q.2 a b) <;> cases a <;> cases b <;>
      simp_all [equalityRows,forbidden]
  · intro exactBoundary
    have result (a b : Bool) : Probe.scan k (specification f q.1 q.2 a b) = (a != b) := by
      have truth := (test a b).trans (exactBoundary a b)
      cases h : Probe.scan k (specification f q.1 q.2 a b) <;> cases a <;> cases b <;> simp_all
    simp [summary,bits,result,equalityRows]

def equalityRegion (k : Nat) (f : CNF Nat) (q : Region) : Bool :=
  valid k f q && (summary k f q.1 q.2 == equalityRows q.1)

def recover (k : Nat) (f : CNF Nat) : List Region :=
  (allRegions k f).filter (equalityRegion k f)

theorem mem_recover {k : Nat} {f : CNF Nat} {q : Region} :
    q ∈ recover k f ↔ q.1.1 ∈ f.distinctVars ∧ q.1.2 ∈ f.distinctVars ∧
      Allowed f k q.1 q.2 ∧ ExactEquality f q := by
  rw [recover,List.mem_filter,mem_allRegions,equalityRegion,Bool.and_eq_true,valid_iff,beq_iff_eq]
  constructor
  · rintro ⟨⟨left,right,_,_⟩,ok,eq⟩
    exact ⟨left,right,ok,(summary_eq_equalityRows ok).mp eq⟩
  · rintro ⟨left,right,ok,relation⟩
    exact ⟨⟨left,right,ok.2.2.2.2.2.1,ok.2.2.2.2.1⟩,ok,(summary_eq_equalityRows ok).mpr relation⟩

theorem reduceAt_count {k : Nat} {f : CNF Nat} {q : Region} (ok : Allowed f k q.1 q.2)
    (left : q.1.1 ∈ f.distinctVars) (right : q.1.2 ∈ f.distinctVars) :
    (reduceAt k f q.1 q.2).numVars + q.2.toFinset.card ≤ f.numVars := by
  let before := f.distinctVars.toFinset
  let after := (reduceAt k f q.1 q.2).distinctVars.toFinset
  let interior := q.2.toFinset
  have kept : after ⊆ before := fun _ hx =>
    List.mem_toFinset.mpr (reduce_vars ok left right _ (List.mem_toFinset.mp hx)).1
  have included : interior ⊆ before := fun _ hx => List.mem_toFinset.mpr (ok.2.2.2.2.1 (List.mem_toFinset.mp hx))
  have apart : Disjoint after interior := Finset.disjoint_left.mpr fun _ hx hy =>
    (reduce_vars ok left right _ (List.mem_toFinset.mp hx)).2 (List.mem_toFinset.mp hy)
  have bound := Finset.card_le_card (Finset.union_subset kept included)
  rw [Finset.card_union_of_disjoint apart] at bound
  simpa only [before,after,interior,List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),
    CNF.length_distinctVars] using bound

theorem recovered_replacement {k : Nat} {f : CNF Nat} {q : Region} (found : q ∈ recover k f) :
    reduceAt k f q.1 q.2 = outsideRows f q.2 ++ equalityRows q.1 ∧
      (∀ a, (reduceAt k f q.1 q.2).eval a = true ↔
        ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ f.eval b = true) ∧
      (reduceAt k f q.1 q.2).numVars + q.2.toFinset.card ≤ f.numVars := by
  obtain ⟨left,right,ok,relation⟩ := mem_recover.mp found
  exact ⟨congrArg (outsideRows f q.2 ++ ·) ((summary_eq_equalityRows ok).mpr relation),
    reduceAt_exact ok,reduceAt_count ok left right⟩

def firstEquality (k : Nat) (f : CNF Nat) : Option Region :=
  (allRegions k f).find? (equalityRegion k f)

theorem firstEquality_mem {k : Nat} {f : CNF Nat} {q : Region} (found : firstEquality k f = some q) :
    q ∈ recover k f :=
  List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found,List.find?_some found⟩

theorem firstEquality_none {k : Nat} {f : CNF Nat} (noneFound : firstEquality k f = none) :
    recover k f = [] := by
  by_contra nonempty
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨listed,correct⟩ := List.mem_filter.mp hq
  have absent := (List.find?_eq_none.mp noneFound) q listed
  simp [correct] at absent

def shrinkEquality (k : Nat) (f : CNF Nat) : CNF Nat :=
  match firstEquality k f with
  | none => f
  | some q => reduceAt k f q.1 q.2

theorem shrinkEquality_sat (k : Nat) (f : CNF Nat) : (shrinkEquality k f).Satisfiable ↔ f.Satisfiable := by
  cases h : firstEquality k f with
  | none => simp [shrinkEquality,h]
  | some q =>
    simpa only [shrinkEquality,h] using reduceAt_sat (mem_recover.mp (firstEquality_mem h)).2.2.1

theorem shrinkEquality_decreases {k : Nat} {f : CNF Nat} {q : Region} (hq : q ∈ recover k f) :
    (shrinkEquality k f).numVars < f.numVars := by
  cases h : firstEquality k f with
  | none => simp [firstEquality_none h] at hq
  | some q =>
    obtain ⟨left,right,ok,_⟩ := mem_recover.mp (firstEquality_mem h)
    simpa only [shrinkEquality,h] using reduce_decreases ok left right

open Cslib Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encRegion := encPair encEnds encNames
private abbrev encInput := encPair encCNF encRegion

theorem endpointPairs_poly :
    ComputableInPolyTime endpointPairs encNames (encList encEnds) := by
  let arg := encPair encNames encNat
  have inner : ComputableInPolyTime (fun p : Names × Nat => p.1.map fun y => (p.2,y))
      arg (encList encEnds) :=
    mapWithInput (fst encNames encNat) ((fst arg encNat).snd'.prod (snd arg encNat))
  exact flatMapWithInput (f := fun (ns : Names) x => ns.map fun y => (x,y)) id' inner

theorem allRegions_poly (k : Nat) : ComputableInPolyTime (allRegions k) encCNF (encList encRegion) := by
  let arg := encPair encCNF encEnds
  have names := CNF.computableInPolyTime_distinctVars encNat
  have interiors := (ConsequenceClosure.shortWords_poly encNat k).comp names
  have inner : ComputableInPolyTime
      (fun p : CNF Nat × Ends => (ConsequenceClosure.shortWords p.1.distinctVars k).map
        fun inside => (p.2,inside)) arg (encList encRegion) :=
    mapWithInput (interiors.comp (fst encCNF encEnds)) ((fst arg encNames).snd'.prod (snd arg encNames))
  exact flatMapWithInput (endpointPairs_poly.comp names) inner

private theorem equalityRows_poly : ComputableInPolyTime equalityRows encEnds encCNF := by
  let l := fst encNat encNat
  let r := snd encNat encNat
  have row (a b : Bool) : ComputableInPolyTime (fun q => forbidden q (a,b)) encEnds BatchBinary.encRow :=
    cons' (l.prod (const (!a))) (cons' (r.prod (const (!b))) (const []))
  exact cons' (row false true) (cons' (row true false) (const []))

private theorem equalityRegion_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Region => equalityRegion k p.1 p.2) encInput encBool :=
  bool_and' (valid_poly k) (beq (summary_poly k) (equalityRows_poly.comp (snd encCNF encRegion).fst'))

theorem recover_poly (k : Nat) : ComputableInPolyTime (recover k) encCNF (encList encRegion) :=
  filterWithInput (allRegions_poly k) (equalityRegion_poly k)

theorem shrinkEquality_poly (k : Nat) : ComputableInPolyTime (shrinkEquality k) encCNF encCNF := by
  have choose : ComputableInPolyTime (firstEquality k) encCNF (encOption encRegion) :=
    findWithInput (allRegions_poly k) (equalityRegion_poly k)
  have machine := optionElimWithInput (body := fun (f : CNF Nat) q => reduceAt k f q.1 q.2)
    choose id' (reduceAt_poly k)
  apply machine.of_enc_eq
  intro f
  cases h : firstEquality k f <;> simp [shrinkEquality,h]

end CanonicalResidual.TwoTerminal

#print axioms CanonicalResidual.TwoTerminal.mem_recover
#print axioms CanonicalResidual.TwoTerminal.recovered_replacement
#print axioms CanonicalResidual.TwoTerminal.recover_poly
#print axioms CanonicalResidual.TwoTerminal.shrinkEquality_poly
#print axioms CanonicalResidual.TwoTerminal.shrinkEquality_decreases
