import ResidualTransversalComponentCheck
import ResidualConflictTransversalInput

/-! Decide the three-component case from raw CNF without running a matching algorithm. -/
namespace CanonicalResidual.ConflictTransversal.ComponentHall

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat
private abbrev encEdge := encPair encNat encNat
private abbrev encEdges := encList encEdge
private abbrev encRows := encList encNames
private abbrev encGraph := encInstance encNat
private abbrev encExpansion := encPair encEdges encNames

private theorem grow_poly : ComputableInPolyTime (fun p : Edges × List Nat => grow p.1 p.2)
    encExpansion encNames := by
  let e := snd encExpansion encEdge
  let vertices := (fst encExpansion encEdge).snd'
  let edges := fst encEdges encNames
  let kept := snd encEdges encNames
  have forward := filterWithInput (test := fun (p : Edges × List Nat) e => p.2.contains e.1)
    edges (contains vertices e.fst')
  have reverse := filterWithInput (test := fun (p : Edges × List Nat) e => p.2.contains e.2)
    edges (contains vertices e.snd')
  have extra := listAppend' ((ComputableInPolyTime.map (snd encNat encNat)).comp forward)
    ((ComputableInPolyTime.map (fst encNat encNat)).comp reverse)
  exact (AutarkyProfile.dedup_poly encNat).comp (listAppend' kept extra)

private theorem ball_poly : ComputableInPolyTime (fun p : Edges × Nat => ball p.1 p.2)
    (encPair encEdges encNat) encNames := by
  let graph := fst encEdges encNat
  let start := cons' (snd encEdges encNat) (const ([] : List Nat))
  let first := grow_poly.comp (graph.prod start)
  let second := grow_poly.comp (graph.prod first)
  exact grow_poly.comp (graph.prod second)

private theorem incident_poly : ComputableInPolyTime incident encEdges encNames := by
  let e := snd encEdges encEdge
  exact flatMapWithInput (f := fun (_ : Edges) e => [e.1,e.2]) id'
    (cons' e.fst' (cons' e.snd' (const ([] : List Nat))))

theorem computableInPolyTime_grow : ComputableInPolyTime (fun p : Edges × List Nat => grow p.1 p.2)
    encExpansion encNames := grow_poly

theorem computableInPolyTime_incident : ComputableInPolyTime incident encEdges encNames := incident_poly

theorem smallCheck_poly : ComputableInPolyTime smallCheck encEdges encBool := by
  have test := unary_le' ((length_list encNat).comp ball_poly) (const 3)
  exact allWithInput (test := fun (edges : Edges) (v : Nat) => decide ((ball edges v).length ≤ 3)) incident_poly test

private theorem triples_poly : ComputableInPolyTime triples encRows encBool := by
  have test := decide_eq' (length_list encNat) (const 3)
  exact allWithInput (test := fun (_ : List (List Nat)) row => decide (row.length = 3)) id'
    (test.comp (snd encRows encNames))

private theorem unique_poly : ComputableInPolyTime uniqueVertices encRows encBool := by
  have flat : ComputableInPolyTime (List.flatten (α := Nat)) encRows encNames := by
    have compute := flatMapWithInput (f := fun (_ : List (List Nat)) r => r) id' (snd encRows encNames)
    simpa only [List.flatMap_id'] using compute
  let size := length_list encNat
  have new := size.comp ((AutarkyProfile.dedup_poly encNat).comp flat)
  exact decide_eq' new (size.comp flat)

private theorem loopless_poly : ComputableInPolyTime loopless encEdges encBool := by
  let e := snd encEdges encEdge
  exact allWithInput (test := fun (_ : Edges) (e : Nat × Nat) => e.1 != e.2) id'
    (bool_not.comp (beq e.fst' e.snd'))

theorem shape_poly : ComputableInPolyTime shape encGraph encBool := by
  let blocks := fst encRows encEdges
  let edges := snd encRows encEdges
  exact bool_and' (bool_and' (triples_poly.comp blocks) (unique_poly.comp blocks))
    (bool_and' (loopless_poly.comp edges) (smallCheck_poly.comp edges))

def tryGraph (g : Instance Nat) : Option Bool := if shape g then some true else none

def tryHall (f : CNF Nat) : Option Bool := (decode f).elim none tryGraph

theorem tryHall_accepts {f : CNF Nat} {g : Instance Nat} (parsed : decode f = some g) (fits : Fits g) :
    tryHall f = some true := by simp [tryHall,parsed,tryGraph,(shape_exact _).mpr fits]

theorem tryHall_exact {f : CNF Nat} {b : Bool} (hit : tryHall f = some b) :
    b = true ↔ f.Satisfiable := by
  cases parsed : decode f with
  | none => simp [tryHall,parsed] at hit
  | some g =>
    by_cases accepted : shape g = true
    · have bit : true = b := by simpa [tryHall,parsed,tryGraph,accepted] using hit
      have model := (decode_exact parsed).mp (shape_sat g ((shape_exact _).mp accepted))
      exact ⟨fun _ => model,fun _ => bit.symm⟩
    · simp [tryHall,parsed,tryGraph,accepted] at hit

private theorem tryGraph_poly : ComputableInPolyTime tryGraph encGraph (encOption encBool) :=
  shape_poly.ite (const (some true)) (const none)

theorem tryHall_poly : ComputableInPolyTime tryHall encCNF (encOption encBool) :=
  optionElimWithInput (body := fun (_ : CNF Nat) g => tryGraph g) decode_poly (const none)
    (tryGraph_poly.comp (snd encCNF encGraph))

def solve (f : CNF Nat) : Option Bool :=
  match tryHall f with
  | some yes => some yes
  | none => ConflictTransversal.solve f

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases checked : tryHall f with
  | none => exact ConflictTransversal.solve_exact (by simpa [solve,checked] using hit)
  | some yes =>
    have same : yes = b := by simpa [solve,checked] using hit
    rw [← same]
    exact tryHall_exact checked

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption encBool) := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) tryHall_poly
    ConflictTransversal.solve_poly ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
  intro f
  cases h : tryHall f <;> simp [solve,h]

theorem radiusTwo_misses_path : (grow Padding.opened (grow Padding.opened [0])).length = 3 ∧
    (ball Padding.opened 0).length = 4 := by decide

def threeTriangles : Instance Nat := ([[0,3,6],[1,4,7],[2,5,8]],
  [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(6,7),(7,8),(8,6)])

open ParityElimination.WidthTwo.IsolatedTriangles in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem threeTriangles_decided : decode (formula threeTriangles) = some threeTriangles ∧
    ConflictTransversal.solve (formula threeTriangles) = none ∧ solve (formula threeTriangles) = some true := by
  let f := formula threeTriangles
  change decode f = some threeTriangles ∧ ConflictTransversal.solve f = none ∧ solve f = some true
  refine ⟨by decide,?_,by decide⟩
  have noTwo : ConflictTransversal.solveRaw f = none := by decide
  have noSemantic : SemanticMinorityGuards.pick f = none := by decide
  have noShared : SharedMinorityTail.pickTail f = none := by decide
  have noPivot : pickThreeRead f = none := by decide
  have semanticFixed : SemanticMinorityGuards.finish f = f :=
    Function.iterate_fixed (show SemanticMinorityGuards.squeeze f = f by
      simp [SemanticMinorityGuards.squeeze,noSemantic]) f.length
  have sharedFixed : SharedMinorityTail.finishShare f = f :=
    Function.iterate_fixed (show SharedMinorityTail.shareStep f = f by
      simp [SharedMinorityTail.shareStep,noShared]) (SharedMinorityTail.distinctNames f).length
  have pivotFixed : finishThreeRead f = f :=
    Function.iterate_fixed (show threeReadStep f = f by simp [threeReadStep,noPivot]) f.length
  have settled : settleSource f = f :=
    Function.iterate_fixed (show resolveTwoReads f = f by decide) f.length
  simp only [ConflictTransversal.solve,noTwo,SemanticMinorityGuards.solve,semanticFixed,
    SharedMinorityTail.solveAfterShare,sharedFixed,solveThreeRead,pivotFixed,solveSettled,settled]; decide

theorem threeSquares_refused : tryHall (formula (fourBlocks,threeSquares)) = none ∧
    ¬ (formula (fourBlocks,threeSquares)).Satisfiable :=
  ⟨by decide,fun model => threeSquares_noTransversal ((formula_sat _).mp model)⟩

end CanonicalResidual.ConflictTransversal.ComponentHall

#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.shape_poly
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.tryHall_accepts
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.solve_exact
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.solve_poly
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.radiusTwo_misses_path
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.threeTriangles_decided
#print axioms CanonicalResidual.ConflictTransversal.ComponentHall.threeSquares_refused
