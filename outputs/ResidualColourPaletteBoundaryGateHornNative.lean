import ResidualColourPaletteBoundaryGateHorn
import ResidualColourPaletteBoundaryGateSymbolicNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Horn

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open Interface (Names Region)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair (encPair L L) R
private abbrev Ps := encList P
private abbrev I := encPair Ps C
private abbrev V := encList N
private abbrev RegionEnc := encPair I V
private abbrev F := encPair C C
private abbrev Reply := encOption C

private theorem complement_poly : ComputableInPolyTime complement R B := by
  have neg : ComputableInPolyTime flip L L := by unfold flip; fun_prop
  exact anyWithInput (test := fun (r : Clause Nat) l => r.contains (flip l)) id'
    (contains (fst R L) (neg.comp (snd R L)))

private theorem normalize_poly : ComputableInPolyTime normalize C C := by
  have unique := ComputableInPolyTime.map (AutarkyProfile.dedup_poly L)
  exact (filter (bool_not.comp complement_poly)).comp unique

private theorem shorter_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => shorter p.1 p.2) (encPair R R) B := by
  let left := fst R R
  let right := snd R R
  let count := length_list L
  let size := unary_lt' (count.comp left) (count.comp right)
  let query := fst (encPair R R) L
  let l := snd (encPair R R) L
  have sub := allWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.2.contains l)
    left (contains (right.comp query) l)
  exact bool_and' size sub

theorem minimal_poly : ComputableInPolyTime minimal C C := by
  let arg := fst (encPair C R) R
  let candidate := snd (encPair C R) R
  have subsumed := anyWithInput (test := fun (p : CNF Nat × Clause Nat) c => shorter c p.2)
    (fst C R) (shorter_poly.comp (candidate.prod ((snd C R).comp arg)))
  have prune := filterWithInput (test := fun (f : CNF Nat) d => !(f.any fun c => shorter c d)) id'
    (bool_not.comp subsumed)
  exact prune.comp normalize_poly

private theorem candidates_poly : ComputableInPolyTime candidates F C := by
  let left := fst C C
  let right := snd C C
  let q := fst F R
  let row := snd F R
  have yes := contains (right.comp q) row
  have common := filterWithInput (test := fun (p : Symbolic.Phases) r => p.2.contains r) left yes
  have onlyLeft := filterWithInput (test := fun (p : Symbolic.Phases) r => !p.2.contains r)
    left (bool_not.comp yes)
  have onlyRight := filterWithInput (test := fun (p : Symbolic.Phases) r => !p.1.contains r)
    right (bool_not.comp (contains (left.comp q) row))
  exact listAppend' common (SharedProduct.products_poly.comp (onlyLeft.prod onlyRight))

theorem project_union_poly : ComputableInPolyTime projectUnion (encPair V F) C := by
  let names := fst V F
  let frames := snd V F
  have low := Symbolic.project_poly.comp (((fst C C).comp frames).prod names)
  have high := Symbolic.project_poly.comp (((snd C C).comp frames).prod names)
  exact minimal_poly.comp (candidates_poly.comp (low.prod high))

theorem summarize_poly : ComputableInPolyTime summarize RegionEnc Reply := by
  let boundary := (snd I V).comp (fst RegionEnc F)
  have summary := project_union_poly.comp (boundary.prod (snd RegionEnc F))
  exact optionMapWithInput (f := fun (r : Region) p => projectUnion (r.2,p)) Symbolic.phases_poly summary

theorem compile_poly : ComputableInPolyTime compile I Reply :=
  (Symbolic.assemble_poly summarize_poly).comp Interface.prepare_poly

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  have choose := Orientation.decideHorn_poly.comp (snd I C)
  refine (optionElimWithInput (body := fun (_ : Input) f => Orientation.decideHorn f)
    compile_poly (const none) choose).of_enc_eq ?_
  intro q
  unfold run
  cases compile q <;> rfl

private def packets : List HeadBudget.Packet :=
  [(((0,true),(1,true)),[]),(((2,true),(3,true)),[])]

private def oldWide : Input :=
  (packets,[[(0,false),(8,false)],[(8,true),(0,true)],[(12,true),(4,true)],[(4,false),(12,false)],
    [(Native.left 0,true),(Native.left 1,true)],[(Native.source 1,true),(16,true)]])

private def focus (q : Input) : Region :=
  ((Interface.regions (Interface.prepare q)).find? fun r => r.2.length == 3).getD (([],[]),[])

theorem recovered_control :
    run oldWide = some true ∧
      (summarize (focus oldWide)).any (fun f =>
        (f.any fun c => c.length == 3) && f.all (fun c => decide (c.length ≤ 3))) = true := by
  decide +kernel

private def coupled (sign : Bool) : Input :=
  (packets,[[(0,true),(8,true)],[(2,true),(10,true)],[(4,true),(12,true)],[(6,true),(14,true)],
    [(Native.left 0,sign),(Native.left 1,sign)]])

theorem coupling_controls :
    run (coupled true) = some true ∧ (compile (coupled false)).isSome = true ∧ run (coupled false) = none := by
  decide +kernel

theorem no_common_orientation {f : CNF Nat} (compiled : compile (coupled false) = some f) :
    ¬ Orientation.Renamable f := by
  intro good
  have verdict := run_total compiled good
  rw [coupling_controls.2.2] at verdict
  cases verdict

private def offSources (x : Nat) : Bool := decide (8 ≤ x)

theorem incompatible_satisfiable : Feasible (coupled false) := by
  refine ⟨offSources,(Components.model_slots _ _).mpr ⟨by decide +kernel,?_⟩⟩
  intro k hk
  rcases List.mem_pair.mp (show k ∈ [((((0,true),(1,true)),[]),0),((((2,true),(3,true)),[]),1)] from hk)
    with rfl | rfl <;> simp [Components.Slot,Native.left,Native.right,Native.carry,Native.source,Literal.eval,offSources]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Horn
