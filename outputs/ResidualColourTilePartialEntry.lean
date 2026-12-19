import ResidualColourTilePartialCoverage
import ResidualColourTilePartialCertificate
import ResidualColourTileScanRun

namespace CanonicalResidual.ColourApexFold.TilePartialScan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem scan_complete {g : Graph} {e hole : Edge} {r : List Nat} {u : Nat → Nat}
    (allowed : hole ∈ TilePartialBlueprint.doubleCuts) (ready : TileMatcher.meeting (g,e,r) = true)
    (shape : TileKeys.Renames (TilePartialBlueprint.double hole) (TileMask.patch g e r) u)
    (first : u 0 = e.1) (last : u 22 = e.2) : scan g ≠ none :=
  scan_complete_of_separate allowed (TilePartialBlueprint.cut_separates allowed) ready shape first last

def step (g : Graph) : Graph := (scan g).getD g

theorem step_exact (g : Graph) : Colourable (step g) 3 ↔ Colourable g 3 := by
  cases hit : scan g with
  | none => simp [step,hit]
  | some next => simpa [step,hit] using scan_exact hit

theorem step_poly : ComputableInPolyTime step TileKeys.encNetwork TileKeys.encNetwork :=
  optionGetDWithInput scan_poly (id' (encIn := TileKeys.encNetwork))

def reduceCNF (cap : Nat) (f : CNF Nat) : Option Graph :=
  SequentialPeel.run cap (step (TileScan.run (OnePortPeel.run (OrientationFeedback.compile f))))

theorem reduce_cnf_exact (cap : Nat) (f : CNF Nat) :
    PairQuotient.Feasible (reduceCNF cap f) ↔ f.Satisfiable :=
  (SequentialPeel.run_exact cap _).trans ((step_exact _).trans ((TileScan.run_exact _).trans
    ((OnePortPeel.run_exact _).trans (OrientationFeedback.compile_exact f))))

attribute [local irreducible] SequentialPeel.run step TileScan.run OnePortPeel.run OrientationFeedback.compile in
theorem reduce_cnf_poly (cap : Nat) :
    ComputableInPolyTime (reduceCNF cap) encCNF (encOption TileKeys.encNetwork) :=
  (SequentialPeel.run_poly cap).comp
    (step_poly.comp (TileScan.run_poly.comp (OnePortPeel.run_poly.comp OrientationFeedback.compile_poly)))

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool := SequentialPeel.classify (reduceCNF cap f)

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := (SequentialPeel.classify_exact found).trans (reduce_cnf_exact cap f)

attribute [local irreducible] reduceCNF SequentialPeel.classify in
theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF (encOption encBool) :=
  SequentialPeel.classify_poly.comp (reduce_cnf_poly cap)

private def renamedVertex (v : Nat) : Nat := 911 - 11*v

private def renamedSplit : TwoPortProjection.Proposal :=
  let reference := TilePartialBlueprint.double (2,8)
  let r := (TilePartialBlueprint.retained [2,8]).map renamedVertex
  let outer : Edge := (renamedVertex 0,renamedVertex 22)
  let localEdges := reference.2.map fun p => (renamedVertex p.1,renamedVertex p.2)
  (((reference.1.map renamedVertex).reverse,outer::localEdges),outer,r.reverse)

theorem renamed_split_is_found : scan renamedSplit.1 ≠ none := by
  let p := renamedSplit
  let reference := TilePartialBlueprint.double (2,8)
  let host := TileMask.patch p.1 p.2.1 p.2.2
  let mapping := reference.1.map fun v => (v,renamedVertex v)
  have ready : TileMatcher.meeting p = true := by decide +kernel
  have accepted : TileMatcher.verify reference host p.2.1 mapping = true := by decide +kernel
  obtain ⟨closed,nodup⟩ := TileMatcher.meeting_exact.mp ready
  obtain ⟨relabeled,first,last⟩ := TileMatcher.verify_sound (TilePartialBlueprint.graph_nodup _)
    (TileMatcher.patch_nodup closed nodup) accepted
  exact scan_complete (TilePartialBlueprint.mem_doubleCuts.mpr (by decide : 0 < 2 ∧ 2 < 8 ∧ 8 < 22))
    ready relabeled first last

theorem equal_ranks_cannot_always_be_merged (n : Nat) :
    (∀ phase,TwoPortProjection.Phase LargeGirthPadding.fragment (0,22)
      (TilePartialBlueprint.retained [1,4,18,20]) phase) ∧
    ¬ ∃ paint : Nat → Fin 3,Proper (TilePartialBlueprint.graph [1,4,18,20])
      (fun v => paint (TileKeys.lookup 0
        (AnchoredRefinement.refine (TilePartialBlueprint.graph [1,4,18,20]) (0,22) n) v)) := by
  refine ⟨TilePartialBlueprint.both_phases (v := 1) (by decide) (by decide) List.mem_cons_self,?_⟩
  rintro ⟨paint,correct⟩
  have left : 2 ∈ (TilePartialBlueprint.graph [1,4,18,20]).1 := by decide +kernel
  have right : 14 ∈ (TilePartialBlueprint.graph [1,4,18,20]).1 := by decide +kernel
  have edge : adjacent (TilePartialBlueprint.graph [1,4,18,20]) 2 14 = true := by decide +kernel
  exact correct 2 left 14 right edge (congrArg paint (TilePartialBlueprint.four_hole_symmetry n))

end CanonicalResidual.ColourApexFold.TilePartialScan
