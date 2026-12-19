import ResidualConflictTransversal

namespace CanonicalResidual.ConflictTransversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encInstance (enc : V ↪ List Bool) : Instance V ↪ List Bool :=
  encPair (encList (encList enc)) (encList (encPair enc enc))

abbrev encVertex : Vertex ↪ List Bool := encPair encUnary encUnary
private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encIndexedRow := encPair encRow encUnary
private abbrev encIndexedLit := encPair encLit encUnary
private abbrev encSite := encPair encVertex encLit
private abbrev encSites := encList encSite
private abbrev encEdge := encPair encVertex encVertex

private theorem rowSites_poly : ComputableInPolyTime rowSites encIndexedRow encSites := by
  let p := fst encIndexedRow encIndexedLit
  let q := snd encIndexedRow encIndexedLit
  exact mapWithInput (f := fun p q => ((p.2,q.2),q.1))
    ((zipIdx encLit).comp (fst encRow encUnary)) ((p.snd'.prod q.snd').prod q.fst')

private theorem block_eq (p : Clause Nat × Nat) : block p = (rowSites p).map Prod.fst := by
  unfold block rowSites
  rw [List.map_map, List.range_eq_range', ← List.zipIdx_map_snd 0 p.1,List.map_map]
  rfl

private theorem block_poly : ComputableInPolyTime block encIndexedRow (encList encVertex) := by
  exact (ComputableInPolyTime.map (fst encVertex encLit)).comp rowSites_poly |>.of_enc_eq
    (fun p => congrArg (encList encVertex) (block_eq p))

private theorem blocks_poly : ComputableInPolyTime blocks encCNF (encList (encList encVertex)) :=
  (ComputableInPolyTime.map block_poly).comp (zipIdx encRow)

private theorem sites_poly : ComputableInPolyTime sites encCNF encSites :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => rowSites p) (zipIdx encRow)
    (rowSites_poly.comp (snd encCNF encIndexedRow))

theorem computableInPolyTime_blocks : ComputableInPolyTime blocks encCNF (encList (encList encVertex)) :=
  blocks_poly

theorem computableInPolyTime_sites : ComputableInPolyTime sites encCNF (encList (encPair encVertex BatchBinary.encLit)) :=
  sites_poly

private theorem edgesFrom_poly : ComputableInPolyTime
    (fun p : List Site × Site => (p.1.filter (contrast p.2)).map (fun y => (p.2.1,y.1)))
    (encPair encSites encSite) (encList encEdge) := by
  let ctx := encPair encSites encSite
  let x := (fst ctx encSite).snd'
  let y := snd ctx encSite
  have signs := bool_and' x.snd'.snd' (bool_not.comp y.snd'.snd')
  have same := beq x.snd'.fst' y.snd'.fst'
  have matching := filterWithInput (test := fun (p : List Site × Site) y => contrast p.2 y)
    (fst encSites encSite) (bool_and' signs same)
  exact mapWithInput (f := fun (p : List Site × Site) y => (p.2.1,y.1)) matching
    (x.fst'.prod y.fst')

private theorem conflicts_poly : ComputableInPolyTime conflicts encSites (encList encEdge) :=
  flatMapWithInput (f := fun xs x => (xs.filter (contrast x)).map (fun y => (x.1,y.1))) id' edgesFrom_poly

theorem encode_poly : ComputableInPolyTime encode encCNF (encInstance encVertex) :=
  blocks_poly.prod (conflicts_poly.comp sites_poly)

private def rejectSource : CNF Nat := [[(0,true)],[(0,false)]]

private def sourceCheck (f : CNF Nat) : Bool := ThreeSATThree.syntaxCheck f && !f.contains []

private theorem sourceCheck_exact (f : CNF Nat) : sourceCheck f = true ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ (∀ v, f.vars.count v ≤ 3)) ∧ [] ∉ f := by
  simp only [sourceCheck,Bool.and_eq_true,ThreeSATThree.syntaxCheck_iff,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.contains_iff_mem]

def reduce (f : CNF Nat) : Instance Vertex :=
  if sourceCheck f then encode f else encode rejectSource

theorem reduce_poly : ComputableInPolyTime reduce encCNF (encInstance encVertex) := by
  have nonempty := bool_not.comp (contains (id' (encIn := encCNF)) (const ([] : Clause Nat)))
  have check := bool_and' ThreeSATThree.computableInPolyTime_syntaxCheck nonempty
  exact check.ite encode_poly (const (encode rejectSource))

def WellShaped (g : Instance Vertex) : Prop :=
  Bounded g ∧ SmallComponents g ∧ (∀ B ∈ g.1, 0 < B.length) ∧ (∀ v, (v,v) ∉ g.2)

def Decision : Set (Instance Vertex) := {g | WellShaped g ∧ HasTransversal g}

theorem reduce_shape (f : CNF Nat) : WellShaped (reduce f) := by
  have fromSource (q : CNF Nat) (yes : sourceCheck q = true) : WellShaped (encode q) := by
    obtain ⟨⟨width,cap⟩,noEmpty⟩ := (sourceCheck_exact q).mp yes
    refine ⟨encode_bounded q width cap,encode_components q cap,?_,?_⟩
    · intro B used
      obtain ⟨⟨r,i⟩,seen,rfl⟩ := List.mem_map.mp used
      have row := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp seen)
      cases r with
      | nil => exact (noEmpty row).elim
      | cons l ls => simp [block]
    · intro v loop
      obtain ⟨l,m,left,right,pos,neg,_⟩ := edge_iff.mp loop
      have same := Option.some.inj (left.symm.trans right)
      subst m
      simp [pos] at neg
  by_cases yes : sourceCheck f = true
  · simpa only [reduce,ite_eq_left yes] using fromSource f yes
  · simpa only [reduce,ite_eq_right yes] using fromSource rejectSource (by decide)

theorem reduce_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ reduce f ∈ Decision := by
  change f ∈ ThreeSATThree ↔ WellShaped (reduce f) ∧ HasTransversal (reduce f)
  rw [and_iff_right (reduce_shape f)]
  by_cases yes : sourceCheck f = true
  · obtain ⟨⟨width,cap⟩,_⟩ := (sourceCheck_exact f).mp yes
    rw [reduce,ite_eq_left yes,encode_exact]
    exact ⟨fun h => h.2.2,fun sat => ⟨width,cap,sat⟩⟩
  · rw [reduce,ite_eq_right yes,encode_exact]
    constructor
    · intro h
      obtain ⟨a,model⟩ := h.2.2
      have noEmpty : [] ∉ f := by
        intro used
        have empty := (CNF.eval_eq_true_iff ..).mp model [] used
        simp at empty
      exact (yes ((sourceCheck_exact f).mpr ⟨⟨h.1,h.2.1⟩,noEmpty⟩)).elim
    · simp [rejectSource,CNF.Satisfiable,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem decision_hard : NPHard (encInstance encVertex) Decision :=
  ThreeSATThree_npHard.trans ⟨reduce,reduce_poly,reduce_exact⟩

def checkedSource (f : CNF Nat) : CNF Nat := if sourceCheck f then f else rejectSource

theorem checkedSource_limits (f : CNF Nat) :
    (∀ r ∈ checkedSource f, 0 < r.length ∧ r.length ≤ 3) ∧
      (∀ x, (checkedSource f).vars.count x ≤ 3) := by
  have valid (g : CNF Nat) (ok : sourceCheck g = true) :
      (∀ r ∈ g, 0 < r.length ∧ r.length ≤ 3) ∧ (∀ x, g.vars.count x ≤ 3) := by
    obtain ⟨⟨width,cap⟩,noEmpty⟩ := (sourceCheck_exact g).mp ok
    exact ⟨fun r used => ⟨List.length_pos_of_ne_nil (fun eq => noEmpty (eq ▸ used)),width r used⟩,cap⟩
  by_cases ok : sourceCheck f = true
  · simpa only [checkedSource,ite_eq_left ok] using valid f ok
  · simpa only [checkedSource,ite_eq_right ok] using valid rejectSource (by decide)

theorem checkedSource_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ (checkedSource f).Satisfiable := by
  have same : reduce f = encode (checkedSource f) := by
    by_cases ok : sourceCheck f = true <;> simp [reduce,checkedSource,ok]
  have correct := (reduce_exact f).trans (and_iff_right (reduce_shape f))
  rw [same,encode_exact] at correct
  exact correct

theorem checkedSource_poly : ComputableInPolyTime checkedSource encCNF encCNF := by
  have nonempty := bool_not.comp (contains (id' (encIn := encCNF)) (const ([] : Clause Nat)))
  have check := bool_and' ThreeSATThree.computableInPolyTime_syntaxCheck nonempty
  exact check.ite id' (const rejectSource)

end CanonicalResidual.ConflictTransversal

#print axioms CanonicalResidual.ConflictTransversal.reduce_exact
#print axioms CanonicalResidual.ConflictTransversal.reduce_shape
#print axioms CanonicalResidual.ConflictTransversal.decision_hard
