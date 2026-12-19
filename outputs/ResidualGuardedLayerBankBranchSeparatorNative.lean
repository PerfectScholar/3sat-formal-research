import ResidualGuardedLayerBankBranchSeparatorSolve
import ResidualGuardedLayerBankBranchComponentNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorNative

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either_poly)

set_option maxHeartbeats 1900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Q := encodeQuery
private abbrev W := encList Q
private abbrev G := encList V
private abbrev J := encPair Q N
private abbrev P := encPair Q W
private abbrev S := encPair B B
private abbrev H := encPair N S
private abbrev F := encPair O O
private abbrev U := encPair Q Q
private abbrev T := encList F

private theorem outside_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => outside p.1 p.2) (encPair N R) R := by
  let arg := encPair N R
  let pinned := cons' (fst arg L).fst' (const ([] : Names) (encOut := V))
  exact filterWithInput (test := fun (p : Nat × Clause Nat) l => !(([p.1] : Names).contains l.1)) (snd N R)
    (bool_not.comp (contains pinned (snd arg L).fst'))

theorem layout_poly : ComputableInPolyTime (fun p : Request => layout p.1 p.2) J C := by
  have atRow := outside_poly.comp ((fst J R).snd'.prod (snd J R))
  exact mapWithInput (f := fun (p : Request) r => outside p.2 r) (scopes_poly.comp (fst Q N)) atRow

theorem blocks_poly : ComputableInPolyTime (fun p : Request => blocks p.1 p.2) J G :=
  ClosedComponentSqueeze.components_poly.comp layout_poly

theorem header_poly : ComputableInPolyTime (fun p : Request => header p.1 p.2) J Q := by
  let q := fst Q N
  have noPrivate := (listIsEmpty' L).comp outside_poly
  have testExt := noPrivate.comp ((fst J R).snd'.prod (snd J R))
  have findExt := filterWithInput (test := fun (p : Request) r => (outside p.2 r).isEmpty) q.fst' testExt
  have testPlan := noPrivate.comp ((fst J C).snd'.prod ((flatten L).comp (snd J C)))
  have findPlans := filterWithInput (test := fun (p : Request) (g : Plan) => (outside p.2 g.flatten).isEmpty) q.snd' testPlan
  exact findExt.prod findPlans

theorem prepare_poly : ComputableInPolyTime prepare J P := by
  have piece := part_poly.comp ((fst J V).fst'.prod (snd J V))
  exact header_poly.prod (mapWithInput (f := fun (p : Request) b => part p.1 b) blocks_poly piece)

private theorem fixed_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Request => cut p.1 (p.2,bit)) J Q :=
  cut_poly.comp ((fst Q N).prod ((snd Q N).prod (const bit (encOut := B))))

theorem cofactors_poly : ComputableInPolyTime cofactors J U := (fixed_poly false).prod (fixed_poly true)

theorem live_poly : ComputableInPolyTime live J S := by
  have first := bool_not.comp (impossible_poly.comp (fst Q Q))
  have second := bool_not.comp (impossible_poly.comp (snd Q Q))
  exact (first.prod second).comp cofactors_poly

attribute [local irreducible] Board.run cut

theorem askBoth_poly (k : Nat) : ComputableInPolyTime (askBoth k) U F := by
  let stage := (id' (encIn := U)).prod ((Board.run_poly k).comp (fst Q Q))
  let q := fst U O
  let cached := snd U O
  let same := beq q.fst' q.snd'
  let yes := cached.prod cached
  let no := cached.prod ((Board.run_poly k).comp q.snd')
  exact (same.ite yes no).comp stage

theorem ask_poly (k : Nat) : ComputableInPolyTime (ask k) (encPair H Q) F := by
  let front := fst H Q
  let target := (snd H Q).prod front.fst'
  let bit₀ := front.snd'.fst'
  let bit₁ := front.snd'.snd'
  let left := (Board.run_poly k).comp ((fixed_poly false).comp target)
  let right := (Board.run_poly k).comp ((fixed_poly true).comp target)
  let both := (askBoth_poly k).comp (cofactors_poly.comp target)
  let empty := const (none : Option Bool) (encIn := encPair H Q) (encOut := O)
  exact bit₀.ite (bit₁.ite both (left.prod empty)) (bit₁.ite (empty.prod right) (empty.prod empty))

theorem answers_poly (k : Nat) : ComputableInPolyTime (answers k) (encPair H W) T := by
  let arg := encPair H W
  let offer := (ask_poly k).comp ((fst arg Q).fst'.prod (snd arg Q))
  exact mapWithInput (f := fun (p : Capture × List Query) q => ask k (p.1,q)) (snd H W) offer

private theorem meet_poly : ComputableInPolyTime meet (encList O) O := by
  let list := encList O
  have no := contains (id' (encIn := list)) (const (some false))
  have all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) id'
    (beq (snd list O) (const (some true)))
  exact no.ite (const (some false)) (all.ite (const (some true)) (const none))

private theorem collect_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Status × List Profile => collect p.1 p.2 bit) (encPair S T) O := by
  let flags := fst S T
  let replies := snd S T
  cases bit
  · exact flags.fst'.ite (meet_poly.comp ((map (fst O O)).comp replies)) (const (some false))
  · exact flags.snd'.ite (meet_poly.comp ((map (snd O O)).comp replies)) (const (some false))

theorem finish_poly (k : Nat) : ComputableInPolyTime (finish k) (encPair N P) F := by
  let input := encPair N P
  let group := snd N P
  let flags := live_poly.comp (group.fst'.prod (fst N P))
  let stage := (id' (encIn := input)).prod flags
  let old := fst input S
  let liveFlags := snd input S
  let arguments := (old.fst'.prod liveFlags).prod old.snd'.snd'
  let data := liveFlags.prod ((answers_poly k).comp arguments)
  exact (((collect_poly false).prod (collect_poly true)).comp data).comp stage

theorem inspect_poly (k : Nat) : ComputableInPolyTime (inspect k) J F :=
  (finish_poly k).comp ((snd Q N).prod prepare_poly)

theorem probe_poly (k : Nat) : ComputableInPolyTime (probe k) J O := by
  let project := cons' (fst O O) (cons' (snd O O) (const [] (encOut := encList O)))
  exact (either_poly.comp project).comp (inspect_poly k)

theorem candidates_poly : ComputableInPolyTime candidates Q V :=
  (CNF.computableInPolyTime_distinctVars N).comp scopes_poly

theorem scan_poly (k : Nat) : ComputableInPolyTime (scan k) Q O :=
  findSome_poly (offer := fun q v => probe k (q,v)) candidates_poly (probe_poly k)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) Q O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) (Components.run_poly k) (scan_poly k)
    ((optionSome B).comp (snd Q B))).of_enc_eq (fun q => by unfold run; cases Components.run k q <;> rfl)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Q O :=
  (run_poly k).comp normalize_poly

theorem checked_poly (k : Nat) : ComputableInPolyTime (checked k) (encPair C Q) O :=
  (beq (fst C Q) (source_poly.comp (snd C Q))).ite ((solve_poly k).comp (snd C Q)) (const none)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.Separator
