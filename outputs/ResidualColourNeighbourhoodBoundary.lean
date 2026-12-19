import ResidualColourNeighbourhoodTwoPortNative
import ResidualNonGrowingPivotWideModeProjection

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph Edge Proper adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped)
open CanonicalResidual.BinaryFrameMonomials (center)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ParityElimination (ParityCNF parityEval)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Linked)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring (linkedCheck_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TerminalCut.IncidentEquality
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (Bipartite coloring recognizes_bipartite layout_colors)

set_option maxRecDepth 18500
set_option maxHeartbeats 1450000

abbrev Query := (Graph × List Nat) × List Nat
abbrev Summary := List Nat × ParityCNF
abbrev Cache := List Nat × GuardImplicationTable.Rows

def freePorts (ports third : List Nat) : List Nat :=
  ports.filter (fun v => !third.contains v)

private def xorSystem (es : List Edge) : XORSAT.System :=
  es.map fun e => ⟨[e.1,e.2],true⟩

private theorem xor_pair_rows (es : List Edge) : Wide.PairRows (xorSystem es) := by
  intro r used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
  exact ⟨e.1,e.2,rfl⟩

private theorem xor_graph (es : List Edge) : Wide.graph (xorSystem es) = es := by
  simp only [Wide.graph,xorSystem,List.map_map]
  induction es with
  | nil => rfl
  | cons a es ih => simp only [List.map_cons,ih]; rfl

private theorem bool_pair (a b : Bool) : a + b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem xor_models (es : List Edge) (side : Nat → Bool) :
    (xorSystem es).Holds side ↔ ∀ e ∈ es, side e.1 ≠ side e.2 := by
  constructor
  · intro model e used
    have equation := model (⟨[e.1,e.2],true⟩ : AffineEquation Nat) (List.mem_map_of_mem used)
    apply (bool_pair ..).mp
    simpa [AffineEquation.Holds] using equation
  · intro different r used
    obtain ⟨e,seen,rfl⟩ := List.mem_map.mp used
    simpa [AffineEquation.Holds] using (bool_pair ..).mpr (different e seen)

private theorem arc_linked {es : List Edge} {u v : Nat} (edge : Merge.Arc es u v) : Linked es u v :=
  edge.elim (fun h => Relation.EqvGen.rel (r := fun a b => (a,b) ∈ es) u v h)
    (fun h => Relation.EqvGen.symm _ _ (Relation.EqvGen.rel (r := fun a b => (a,b) ∈ es) v u h))

private theorem reverse_walk {es : List Edge} {u v : Nat} (walk : Merge.Walk es u v) : Merge.Walk es v u := by
  induction walk with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (r := Merge.Arc es) edge.symm).trans ih

private theorem linked_walk {es : List Edge} {u v : Nat} : Linked es u v ↔ Merge.Walk es u v := by
  constructor
  · intro linked
    induction linked with
    | rel x y used => exact Relation.ReflTransGen.single (r := Merge.Arc es) (Or.inl used)
    | refl => exact .refl
    | symm _ _ _ ih => exact reverse_walk ih
    | trans _ _ _ _ _ a b => exact a.trans b
  · intro walk
    induction walk with
    | refl => exact Relation.EqvGen.refl _
    | tail _ edge ih => exact Relation.EqvGen.trans _ _ _ ih (arc_linked edge)

def boundaryRoot (table : GuardImplicationTable.Rows) (ports : List Nat) (v : Nat) : Option Nat :=
  ports.find? (fun u => GuardImplicationTable.path table (v,true) (u,true))

private theorem boundary_root_eq (es : List Edge) (ports : List Nat) (v : Nat) :
    boundaryRoot (Batch.routes es) ports v = Wide.root (Wide.graph (xorSystem es)) ports v := by
  unfold boundaryRoot Wide.root
  rw [xor_graph]
  apply congrArg (fun test => ports.find? test)
  funext u
  apply Bool.eq_iff_iff.mpr
  rw [Batch.route_exact,linkedCheck_exact,linked_walk]

def boundaryRow (cache : Cache) (ports : List Nat) (v : Nat) : ParityCNF :=
  (boundaryRoot cache.2 ports v).elim [] fun r =>
    if v == r then [] else [[([v,r],cache.1.contains v + cache.1.contains r)]]

def boundaryRows (es : List Edge) (base ports : List Nat) : ParityCNF :=
  let cache := (base,Batch.routes es)
  ports.flatMap (boundaryRow cache ports)

private theorem shared_rows_eq {es : List Edge} {base : List Nat}
    (valid : ∀ e ∈ es, base.contains e.1 ≠ base.contains e.2) (ports : List Nat) :
    boundaryRows es base ports = Wide.output (xorSystem es) ports := by
  have baseModel := (xor_models es base.contains).mpr valid
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨base.contains,baseModel⟩
  rw [Wide.output,ite_eq_left yes]
  unfold boundaryRows
  apply List.flatMap_congr
  intro v _
  unfold boundaryRow Wide.row
  change ((boundaryRoot (Batch.routes es) ports v).elim [] _) = _
  rw [boundary_root_eq]
  cases read : Wide.root (Wide.graph (xorSystem es)) ports v with
  | none => rfl
  | some r =>
    have bit : Wide.label (xorSystem es) (v,r) = base.contains v + base.contains r :=
      Wide.label_exact (xor_pair_rows es) baseModel (Wide.root_spec read).2
    simp only [Option.elim_some,bit]

theorem boundary_rows_exact {es : List Edge} {base : List Nat}
    (valid : ∀ e ∈ es, base.contains e.1 ≠ base.contains e.2) (ports : List Nat) (a : Nat → Bool) :
    parityEval (boundaryRows es base ports) a = true ↔
      ∃ side : Nat → Bool, (∀ e ∈ es, side e.1 ≠ side e.2) ∧ ∀ v ∈ ports, side v = a v := by
  rw [shared_rows_eq valid,Wide.output_exact (xor_pair_rows es)]
  exact exists_congr (fun side => and_congr_left' (xor_models es side))

def independent (es : List Edge) (third : List Nat) : Bool :=
  es.all fun e => !(third.contains e.1 && third.contains e.2)

def validSide (es : List Edge) (base : List Nat) : Bool :=
  es.all fun e => base.contains e.1 != base.contains e.2

def fromOutside (ports third : List Nat) (es : List Edge) : Option Summary :=
  let base := center (coloring es)
  if validSide es base then
    some (ports.filter third.contains,boundaryRows es base (freePorts ports third))
  else none

def summarize (q : Query) : Option Summary :=
  let ((g,third),ports) := q
  if independent g.2 third then fromOutside ports third (NeighbourhoodThird.outside g.2 third) else none

def colourBit (paint : Nat → Fin 3) (v : Nat) : Bool := decide (paint v = 1)

def Fits (ports : List Nat) (summary : Summary) (paint : Nat → Fin 3) : Prop :=
  (∀ v ∈ ports, paint v = 2 ↔ v ∈ summary.1) ∧ parityEval summary.2 (colourBit paint) = true

def Extends (q : Query) (desired : Nat → Fin 3) : Prop :=
  ∃ paint : Nat → Fin 3, Proper q.1.1 paint ∧
    (∀ v ∈ q.1.1.1, paint v = 2 ↔ v ∈ q.1.2) ∧ ∀ v ∈ q.2, paint v = desired v

private theorem shade_read {ports third : List Nat} {v : Nat} (used : v ∈ ports) :
    v ∈ ports.filter third.contains ↔ v ∈ third := by simp [used]

private theorem free_read {ports third : List Nat} {v : Nat} :
    v ∈ freePorts ports third ↔ v ∈ ports ∧ v ∉ third := by simp [freePorts]

private theorem valid_center {es : List Edge} (bi : Bipartite es) :
    validSide es (center (coloring es)) = true := by
  apply List.all_eq_true.mpr
  intro e used
  exact bne_iff_ne.mpr (layout_colors ((recognizes_bipartite es).mpr bi) e used)

private theorem low_shades {x y : Fin 3} (hx : x ≠ 2) (hy : y ≠ 2) :
    (decide (x = 1) : Bool) = decide (y = 1) ↔ x = y := by
  revert x y
  decide

private def paintWith (third : List Nat) (side : Nat → Bool) (v : Nat) : Fin 3 :=
  if v ∈ third then 2 else if side v then 1 else 0

private theorem built_class (third : List Nat) (side : Nat → Bool) (v : Nat) :
    paintWith third side v = 2 ↔ v ∈ third := by
  by_cases marked : v ∈ third <;> cases value : side v <;> simp [paintWith,marked,value]

private theorem outside_member {g : Graph} {third : List Nat} {e : Edge} :
    e ∈ NeighbourhoodThird.outside g.2 third ↔ e ∈ g.2 ∧ e.1 ∉ third ∧ e.2 ∉ third := by
  simp [NeighbourhoodThird.outside,Bool.and_eq_true]

private theorem built_proper {g : Graph} {third : List Nat} (indep : independent g.2 third = true)
    {side : Nat → Bool} (splits : ∀ e ∈ NeighbourhoodThird.outside g.2 third, side e.1 ≠ side e.2) :
    Proper g (paintWith third side) := by
  have edgeProof (e : Edge) (used : e ∈ g.2) : paintWith third side e.1 ≠ paintWith third side e.2 := by
    by_cases a : e.1 ∈ third <;> by_cases b : e.2 ∈ third
    · have pass := List.all_eq_true.mp indep e used
      simp [a,b] at pass
    · cases sb : side e.2 <;> simp [paintWith,a,b,sb]
    · cases sa : side e.1 <;> simp [paintWith,a,b,sa]
    · have apart := splits e (outside_member.mpr ⟨used,a,b⟩)
      cases sa : side e.1 <;> cases sb : side e.2 <;> simp_all [paintWith]
  intro u _ v _ next
  exact (adjacent_iff.mp next).elim (edgeProof (u,v)) (fun h => (edgeProof (v,u) h).symm)

theorem summarize_exact {g : Graph} {third ports : List Nat} (scope : Scoped g) (boundary : ports ⊆ g.1)
    (desired : Nat → Fin 3) :
    ((summarize ((g,third),ports)).elim False (fun summary => Fits ports summary desired)) ↔
      Extends ((g,third),ports) desired := by
  let out := NeighbourhoodThird.outside g.2 third
  let base := center (coloring out)
  have requirements (fit : Extends ((g,third),ports) desired) :
      independent g.2 third = true ∧ validSide out base = true := by
    obtain ⟨paint,proper,shade,_⟩ := fit
    have recognized := (NeighbourhoodThird.accepts_set_iff_colour_class scope third).mpr ⟨paint,proper,shade⟩
    obtain ⟨indep,bi⟩ := (NeighbourhoodThird.accepts_set_exact g.2 third).mp recognized
    refine ⟨?_,valid_center bi⟩
    apply List.all_eq_true.mpr
    intro e live
    by_cases first : e.1 ∈ third
    · have last : e.2 ∉ third := fun both => indep e live ⟨first,both⟩
      simp [first,last]
    · simp [first]
  by_cases separate : independent g.2 third = true
  · by_cases has : validSide out base = true
    · have selected : summarize ((g,third),ports) =
          some (ports.filter third.contains,boundaryRows out base (freePorts ports third)) := by
        change (if independent g.2 third then fromOutside ports third out else none) = _
        rw [ite_eq_left separate]
        change (if validSide out base then some _ else none) = _
        rw [ite_eq_left has]
      rw [selected,Option.elim_some]
      have baseValid : ∀ e ∈ out, base.contains e.1 ≠ base.contains e.2 :=
        fun e live => bne_iff_ne.mp (List.all_eq_true.mp has e live)
      constructor
      · rintro ⟨marks,rows⟩
        obtain ⟨side,proper,agrees⟩ := (boundary_rows_exact baseValid _ _).mp rows
        refine ⟨paintWith third side,built_proper separate proper,fun v _ => built_class third side v,?_⟩
        intro v used
        have correctClass := (marks v used).trans (shade_read used)
        by_cases marked : v ∈ third
        · exact ((built_class third side v).mpr marked).trans (correctClass.mpr marked).symm
        · apply (low_shades (fun is => marked ((built_class third side v).mp is))
            (fun is => marked (correctClass.mp is))).mp
          have sideEq := agrees v (free_read.mpr ⟨used,marked⟩)
          cases b : side v <;> simp_all [colourBit,paintWith]
      · rintro ⟨paint,proper,shade,agrees⟩
        refine ⟨fun v used => ?_, (boundary_rows_exact baseValid _ _).mpr
          ⟨colourBit paint,?_,fun v used => congrArg (fun c : Fin 3 => decide (c = 1))
            (agrees v (free_read.mp used).1)⟩⟩
        · rw [← agrees v used,shade_read used]
          exact shade v (boundary used)
        · intro e used
          obtain ⟨original,a,b⟩ := outside_member.mp used
          have live := scope e original
          intro eq
          exact proper e.1 live.1 e.2 live.2 (adjacent_iff.mpr (Or.inl original))
            ((low_shades (fun h => a ((shade e.1 live.1).mp h)) (fun h => b ((shade e.2 live.2).mp h))).mp eq)
    · have absent : summarize ((g,third),ports) = none := by
        change (if independent g.2 third then fromOutside ports third out else none) = none
        rw [ite_eq_left separate]
        change (if validSide out base then some _ else none) = none
        rw [ite_eq_right has]
      rw [absent,Option.elim_none]
      exact iff_of_false id (fun yes => has (requirements yes).2)
  · have absent : summarize ((g,third),ports) = none := by
      change (if independent g.2 third then fromOutside ports third out else none) = none
      rw [ite_eq_right separate]
    rw [absent,Option.elim_none]
    exact iff_of_false id (fun yes => separate (requirements yes).1)

def summaries (g : Graph) (ports : List Nat) : List Summary :=
  ([] :: NeighbourhoodThird.rootCandidates g).filterMap fun third => summarize ((g,third),ports)

theorem summaries_exact {g : Graph} {ports : List Nat} (scope : Scoped g) (boundary : ports ⊆ g.1)
    (paint : Nat → Fin 3) :
    (∃ report ∈ summaries g ports, Fits ports report paint) ↔
      ∃ third ∈ [] :: NeighbourhoodThird.rootCandidates g, Extends ((g,third),ports) paint := by
  constructor
  · rintro ⟨report,listed,valid⟩
    obtain ⟨third,used,emitted⟩ := List.mem_filterMap.mp listed
    exact ⟨third,used,(summarize_exact scope boundary paint).mp (by rwa [emitted,Option.elim_some])⟩
  · rintro ⟨third,used,model⟩
    have yes := (summarize_exact scope (third := third) boundary paint).mpr model
    cases got : summarize ((g,third),ports) with
    | none => simp only [got,Option.elim_none] at yes
    | some report =>
      exact ⟨report,List.mem_filterMap.mpr ⟨third,used,got⟩,by simpa only [got,Option.elim_some] using yes⟩

theorem summaries_length (g : Graph) (ports : List Nat) : (summaries g ports).length ≤ g.1.length+1 :=
  (List.length_filterMap_le _ _).trans (Nat.add_le_add_right (NeighbourhoodThird.candidates_are_distinct_and_bounded g).2 1)

private theorem row_length (data : Cache) (ports : List Nat) (v : Nat) :
    (boundaryRow data ports v).length ≤ 1 := by
  unfold boundaryRow
  cases boundaryRoot data.2 ports v with
  | none => simp
  | some r => by_cases eq : v = r <;> simp [eq]

private theorem rows_length (data : Cache) (ports scan : List Nat) :
    (scan.flatMap (boundaryRow data ports)).length ≤ scan.length := by
  induction scan with
  | nil => rfl
  | cons v tail ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have first := row_length data ports v
    omega

private theorem filter_partition (test : Nat → Bool) (xs : List Nat) :
    (xs.filter test).length + (xs.filter (fun v => !test v)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    cases result : test v <;> simp only [List.filter_cons,result,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

theorem summary_size (q : Query) {s : Summary} (reported : summarize q = some s) :
    s.1.length + s.2.length ≤ q.2.length := by
  rcases q with ⟨⟨g,third⟩,ports⟩
  let out := NeighbourhoodThird.outside g.2 third
  let base := center (coloring out)
  change (if independent g.2 third then fromOutside ports third out else none) = some s at reported
  by_cases inside : independent g.2 third = true
  · rw [ite_eq_left inside] at reported
    change (if validSide out base then some (ports.filter third.contains,boundaryRows out base (freePorts ports third))
      else none) = some s at reported
    by_cases outside : validSide out base = true
    · rw [ite_eq_left outside] at reported
      rw [← Option.some.inj reported]
      have count := rows_length (base,Batch.routes out) (freePorts ports third) (freePorts ports third)
      exact (Nat.add_le_add_left count _).trans_eq (filter_partition third.contains ports)
    · rw [ite_eq_right outside] at reported
      contradiction
  · rw [ite_eq_right inside] at reported
    contradiction

abbrev Word := List Nat × List Nat

def wordPaint (word : Word) (v : Nat) : Fin 3 :=
  if word.1.contains v then 2 else if word.2.contains v then 1 else 0

def wordBit (word : Word) (v : Nat) : Bool := !word.1.contains v && word.2.contains v

def checkFits (ports : List Nat) (summary : Summary) (word : Word) : Bool :=
  (ports.all fun v => word.1.contains v == summary.1.contains v) && parityEval summary.2 (wordBit word)

theorem check_fits_exact (ports : List Nat) (report : Summary) (word : Word) :
    checkFits ports report word = true ↔ Fits ports report (wordPaint word) := by
  have shade (v : Nat) : wordPaint word v = 2 ↔ word.1.contains v = true := by
    cases h : word.1.contains v <;> cases h' : word.2.contains v <;>
      simp only [wordPaint,h,h',Bool.false_eq_true,ite_false,ite_true] <;> decide
  have bit : wordBit word = colourBit (wordPaint word) := by
    funext v
    cases h : word.1.contains v <;> cases h' : word.2.contains v <;>
      simp only [wordBit,colourBit,wordPaint,h,h',Bool.false_eq_true,ite_false,ite_true] <;> decide
  rw [checkFits,Fits,Bool.and_eq_true,bit,List.all_eq_true]
  apply and_congr_left'
  apply forall₂_congr
  intro v _
  rw [shade,← List.contains_iff_mem,beq_iff_eq]
  exact Bool.eq_iff_iff

def admits (g : Graph) (ports : List Nat) (word : Word) : Bool :=
  (summaries g ports).any fun report => checkFits ports report word

theorem admits_exact {g : Graph} {ports : List Nat} (scope : Scoped g) (boundary : ports ⊆ g.1) (word : Word) :
    admits g ports word = true ↔
      ∃ third ∈ [] :: NeighbourhoodThird.rootCandidates g, Extends ((g,third),ports) (wordPaint word) := by
  simp only [admits,List.any_eq_true,check_fits_exact]
  exact summaries_exact scope boundary _

#print axioms boundary_rows_exact
#print axioms summarize_exact
#print axioms summaries_exact
#print axioms summaries_length
#print axioms summary_size
#print axioms check_fits_exact
#print axioms admits_exact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary
