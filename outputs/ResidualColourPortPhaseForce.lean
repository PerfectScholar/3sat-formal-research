import ResidualColourEdgeCutFactorNative
import ResidualColourTilePartialScan

/-! Learn a two-vertex relation from a refutation in one component of the cut. -/
namespace CanonicalResidual.ColourApexFold.PortPhaseForce

open PairQuotient (ScopedEdges candidates mem_candidates normalize)
open TwoPortProjection (interior interior_member)
open TwoPortProjection.Discovery (frame component)
open TilePartialScan (parts)

abbrev Cut := Graph × Edge
abbrev Test := Cut × Bool
abbrev Component := Cut × List Nat
abbrev Learning := Edge × Bool

def materialize (p : Test) : Graph :=
  if p.2 then PairQuotient.identify p.1.1 p.1.2 else PairQuotient.addEdge p.1.1 p.1.2

def Realizes (g : Graph) (e : Edge) (same : Bool) : Prop :=
  ∃ f : Nat → Fin 3, Proper g f ∧ decide (f e.1 = f e.2) = same

theorem materialize_exact {g : Graph} {e : Edge} (scope : ScopedEdges g)
    (first : e.1 ∈ g.1) (last : e.2 ∈ g.1) (apart : e.1 ≠ e.2) (same : Bool) :
    Colourable (materialize ((g,e),same)) 3 ↔ Realizes g e same := by
  cases same
  · simpa [materialize,Realizes,decide_eq_false_iff_not] using PairQuotient.add_exact first last 3
  · simpa [materialize,Realizes] using PairQuotient.identify_exact scope first apart 3

def rejects (p : Test) : Bool := EdgeCutFactor.solveGraph (materialize p) == some false

theorem rejects_sound {g : Graph} {e : Edge} (scope : ScopedEdges g)
    (first : e.1 ∈ g.1) (last : e.2 ∈ g.1) (apart : e.1 ≠ e.2) {same : Bool}
    (hit : rejects ((g,e),same) = true) : ¬ Realizes g e same := by
  have verdict : EdgeCutFactor.solveGraph (materialize ((g,e),same)) = some false := beq_iff_eq.mp hit
  intro model
  exact Bool.false_ne_true ((EdgeCutFactor.solve_graph_exact verdict).mpr
    ((materialize_exact scope first last apart same).mpr model))

def excluded (q : Cut) : Option Bool :=
  if rejects (q,true) then some true else if rejects (q,false) then some false else none

theorem excluded_read {q : Cut} {same : Bool} (hit : excluded q = some same) :
    rejects (q,same) = true := by
  unfold excluded at hit
  split at hit
  · cases hit
    assumption
  · split at hit
    · cases hit
      assumption
    · contradiction

theorem excluded_none (q : Cut) :
    excluded q = none ↔ rejects (q,true) = false ∧ rejects (q,false) = false := by
  cases h : rejects (q,true) <;> cases k : rejects (q,false) <;> simp [excluded,h,k]

def inComponent (p : Component) : Option Bool :=
  excluded (interior p.1.1 p.1.2 p.2,p.1.2)

def fromParts (p : Cut × List (List Nat)) : Option Bool :=
  p.2.findSome? fun r => inComponent (p.1,r)

def atPair (q : Cut) : Option Bool := fromParts (q,parts (frame q))

def scan (g : Graph) : Option Learning :=
  (candidates g).findSome? fun e => (atPair (g,e)).map (e,·)

theorem listed_component {q : Cut} {r : List Nat} (listed : r ∈ parts (frame q)) :
    ∃ seed ∈ (frame q).1, r = component (frame q,seed) := by
  obtain ⟨seed,live,eq⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
  exact ⟨seed,live,eq.symm⟩

theorem local_restriction {g : Graph} {e : Edge} {r : List Nat}
    (closed : TwoPortProjection.Enclosed g e r) {same : Bool} :
    Realizes g e same → Realizes (interior g e r) e same := by
  rintro ⟨f,fit,relation⟩
  exact ⟨f,TwoPortProjection.restrict_interior closed fit,relation⟩

theorem at_pair_sound {g : Graph} {e : Edge} (used : e ∈ candidates g) {same : Bool}
    (hit : atPair (g,e) = some same) : ¬ Realizes g e same := by
  obtain ⟨first,last,lt,_⟩ := mem_candidates.mp used
  obtain ⟨r,listed,answer⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨seed,_,rfl⟩ := listed_component listed
  have closed := TwoPortProjection.Discovery.component_enclosed (q := (g,e)) (seed := seed) first last lt.ne
  have firstIn : e.1 ∈ (interior g e (component (frame (g,e),seed))).1 := interior_member.mpr (.inl rfl)
  have lastIn : e.2 ∈ (interior g e (component (frame (g,e),seed))).1 := interior_member.mpr (.inr (.inl rfl))
  have localScope : ScopedEdges (interior g e (component (frame (g,e),seed))) := OnePortPeel.induced_scope _ _
  exact fun model => rejects_sound localScope firstIn lastIn lt.ne (excluded_read answer)
    (local_restriction closed model)

theorem scan_read {g : Graph} {result : Learning} (hit : scan g = some result) :
    result.1 ∈ candidates g ∧ atPair (g,result.1) = some result.2 := by
  obtain ⟨e,used,found⟩ := List.exists_of_findSome?_eq_some hit
  cases test : atPair (g,e) with
  | none => simp [test] at found
  | some same =>
    have eq : (e,same) = result := by simpa only [test,Option.map_some,Option.some.injEq] using found
    exact eq ▸ ⟨used,test⟩

theorem at_pair_exhausts {q : Cut} (done : atPair q = none) {r : List Nat}
    (used : r ∈ parts (frame q)) (same : Bool) :
    rejects ((interior q.1 q.2 r,q.2),same) = false := by
  have noRegion : inComponent (q,r) = none := List.findSome?_eq_none_iff.mp done r used
  have noTest := (excluded_none _).mp noRegion
  cases same
  · exact noTest.2
  · exact noTest.1

def enforce (p : Graph × Learning) : Graph :=
  normalize (materialize ((p.1,p.2.1),!p.2.2))

theorem enforce_exact {g : Graph} {e : Edge} (scope : ScopedEdges g) (used : e ∈ candidates g)
    {same : Bool} (refuted : ¬ Realizes g e same) : Colourable (enforce (g,e,same)) 3 ↔ Colourable g 3 := by
  obtain ⟨first,last,lt,_⟩ := mem_candidates.mp used
  change Colourable (normalize (materialize ((g,e),!same))) 3 ↔ Colourable g 3
  rw [PairQuotient.normalize_exact,materialize_exact scope first last lt.ne]
  constructor
  · rintro ⟨f,fit,_⟩
    exact ⟨f,fit⟩
  · rintro ⟨f,fit⟩
    have differs : decide (f e.1 = f e.2) ≠ same := fun h => refuted ⟨f,fit,h⟩
    exact ⟨f,fit,by cases same <;> cases h : decide (f e.1 = f e.2) <;> simp_all⟩

theorem enforce_progress {g : Graph} {e : Edge} (used : e ∈ candidates g) (same : Bool) :
    let out := enforce (g,e,same)
    out.1.Sublist g.1 ∧ out.2.Sublist (PairQuotient.pool out.1) ∧
      PairQuotient.potential out < PairQuotient.potential g := by
  cases same
  · exact ⟨List.filter_sublist,PairQuotient.normalize_edges _,PairQuotient.identify_progress used⟩
  · exact ⟨List.Sublist.refl _,PairQuotient.normalize_edges _,PairQuotient.add_progress used⟩

def step (g : Graph) : Graph := (scan g).elim g fun learned => enforce (g,learned)

theorem step_exact {g : Graph} (scope : ScopedEdges g) : Colourable (step g) 3 ↔ Colourable g 3 := by
  cases hit : scan g with
  | none => simp [step,hit]
  | some learned =>
    have info := scan_read hit
    simpa only [step,hit,Option.elim_some,Prod.eta] using
      enforce_exact scope info.1 (at_pair_sound info.1 info.2)

theorem step_progress (g : Graph) :
    step g = g ∨ ((step g).1.Sublist g.1 ∧ (step g).2.Sublist (PairQuotient.pool (step g).1) ∧
      PairQuotient.potential (step g) < PairQuotient.potential g) := by
  cases hit : scan g with
  | none => exact .inl (by simp [step,hit])
  | some learned =>
    exact .inr (by simpa only [step,hit,Option.elim_some,Prod.eta] using
      enforce_progress (scan_read hit).1 learned.2)

end CanonicalResidual.ColourApexFold.PortPhaseForce
