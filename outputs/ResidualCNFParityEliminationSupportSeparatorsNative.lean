import ResidualCNFParityEliminationSupportSeparators
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 3050000
set_option maxRecDepth 8500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev C := encCNF
private abbrev S := encParityCNF
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev T := encPair E B
private abbrev Q := encPair S E

private theorem node_poly : ComputableInPolyTime node N N :=
  binary_mul' (const 2) id'

private theorem tests_poly :
    ComputableInPolyTime (fun p : Edge × Nat => (p.2 == node p.1.1,p.2 == node p.1.2))
      (encPair E N) (encPair B B) := by
  let edge := fst E N
  let v := snd E N
  exact (beq v (node_poly.comp edge.fst')).prod (beq v (node_poly.comp edge.snd'))

private theorem fixed_poly :
    ComputableInPolyTime (fun p : Edge × Nat => fixed p.1 p.2) (encPair E N) B :=
  bool_or.comp tests_poly

private theorem value_poly :
    ComputableInPolyTime (fun p : (Edge × Bool) × Nat => value p.1.1 p.1.2 p.2) (encPair T N) B := by
  let pre := fst T N
  let t := tests_poly.comp (pre.fst'.prod (snd T N))
  exact bool_and' (bool_and' (bool_not.comp t.fst') t.snd') pre.snd'

private theorem condition_poly :
    ComputableInPolyTime (fun p : (Edge × Bool) × Eqn => condition p.1.1 p.1.2 p.2)
      (encPair T encEqn) encEqn := by
  let input := encPair T encEqn
  let header := fst T encEqn
  let row := snd T encEqn
  let vars := encAffineEquation_vars_polyTime N row
  let param := (fst input N).fst'
  let v := snd input N
  let fixedAt := fixed_poly.comp (param.fst'.prod v)
  let remain := filterWithInput (test := fun (p : (Edge × Bool) × Eqn) v => !(fixed p.1.1 v))
    vars (bool_not.comp fixedAt)
  let removed := filterWithInput (test := fun (p : (Edge × Bool) × Eqn) v => fixed p.1.1 v) vars fixedAt
  let replacement := mapWithInput (f := fun (p : (Edge × Bool) × Eqn) v => value p.1.1 p.1.2 v)
    removed (value_poly.comp (param.prod v))
  have bits : ComputableInPolyTime (fun l : List Bool => l) (encList B) encBits := by polytime
  let rhs := bool_xor.comp ((encAffineEquation_rhs_polyTime N row).prod
    (XORSAT.computableInPolyTime_sum.comp (bits.comp replacement)))
  exact encAffineEquation_mk_polyTime N remain rhs

theorem grounded_poly :
    ComputableInPolyTime (fun p : ParityCNF × (Edge × Bool) => grounded p.1 p.2.1 p.2.2)
      (encPair S T) M := by
  let input := encPair S T
  let source := fst S T
  let board := wireBoard_poly.comp (supportEdges_poly.comp source)
  let ctx := (fst input encEqn).snd'
  let row := snd input encEqn
  let adjusted := mapWithInput (f := fun (p : ParityCNF × (Edge × Bool)) e => condition p.2.1 p.2.2 e)
    board (condition_poly.comp (ctx.prod row))
  exact adjusted.prod (labelFrame_poly.comp source)

private theorem merge_poly : ComputableInPolyTime (fun p : Option Bool × Option Bool => merge p.1 p.2)
    (encPair O O) O := by
  let l := fst O O
  let r := snd O O
  let yes := bool_or' (beq l (const (some true))) (beq r (const (some true)))
  let no := bool_and' (beq l (const (some false))) (beq r (const (some false)))
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

theorem inspect_poly (k : Nat) :
    ComputableInPolyTime (fun p : ParityCNF × Edge => inspect k p.1 p.2) Q O := by
  have phase (b : Bool) := (Components.solve_direct_poly k).comp
    (grounded_poly.comp ((fst S E).prod ((snd S E).prod (const (encOut := B) b))))
  exact merge_poly.comp ((phase false).prod (phase true))

theorem sites_poly : ComputableInPolyTime sites S V := by
  have ends := cons' (fst N N) (cons' (snd N N) (const []))
  exact (AutarkyProfile.dedup_poly N).comp ((CanonicalResidual.NAE.listFlatMap_poly ends).comp supportEdges_poly)

theorem cuts_poly : ComputableInPolyTime cuts S Es := by
  have row : ComputableInPolyTime (fun p : ParityCNF × Nat => (sites p.1).map (p.2, ·)) (encPair S N) Es := by
    let ctx := fst (encPair S N) N
    exact mapWithInput (f := fun (p : ParityCNF × Nat) v => (p.2,v)) (sites_poly.comp (fst S N))
      (ctx.snd'.prod (snd (encPair S N) N))
  exact flatMapWithInput (f := fun f u => (sites f).map (u, ·)) sites_poly row

theorem search_poly (k : Nat) : ComputableInPolyTime (search k) S O :=
  findSome_poly (offer := inspect k) cuts_poly (inspect_poly k)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) S O :=
  shapeCheck_poly.ite
    (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (search_poly k) (Cycles.run_poly k))
    (const none)

def runRaw (k : Nat) (f : CNF Nat) : Option Bool := (compileVisible f).bind (run k)

theorem runRaw_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : runRaw k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : compileVisible f with
  | none => simp [runRaw,found] at hit
  | some g =>
    have result : run k g = some b := by simpa [runRaw,found] using hit
    rw [run_exact result]
    constructor
    · rintro ⟨a,fit⟩
      obtain ⟨model,sat,_⟩ := (compileVisible_exact f found a).mp fit
      exact ⟨model,sat⟩
    · rintro ⟨a,sat⟩
      exact ⟨a,(compileVisible_exact f found a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

theorem runRaw_poly (k : Nat) : ComputableInPolyTime (runRaw k) C O := by
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) g => run k g)
    compileVisible_poly (const none) ((run_poly k).comp (snd C S))
  exact machine.of_enc_eq (fun f => by unfold runRaw; cases compileVisible f <;> rfl)

namespace SignedNAE

open CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring
open PairForest (deck)

def fallback (k : Nat) (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then run k (PairForest.compile (deck f) f) else none

def solve (k : Nat) (f : CNF Nat) : Option Bool :=
  (PairForest.solve f).orElse (fun _ => fallback k f)

theorem fallback_exact {k : Nat} {f : CNF Nat} {b : Bool} (got : fallback k f = some b) :
    b = true ↔ f ∈ NAEEUThreeSAT := by
  unfold fallback at got
  split at got
  · rename_i passed
    have proper := (EUThreeSAT.syntaxCheck_iff f).mp passed
    rw [run_exact got]
    change (∃ a, parityEval (PairForest.compile (deck f) f) a = true) ↔
      f.IsExactThreeDistinct ∧ ∃ a, f.evalNAE a = true
    simp only [PairForest.compile_eval proper (Cycles.SignedNAE.deck_covers f),proper,true_and]
  · cases got

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (got : solve k f = some b) :
    b = true ↔ f ∈ NAEEUThreeSAT := by
  cases prev : PairForest.solve f with
  | none => exact fallback_exact (by simpa [solve,prev] using got)
  | some old =>
    have equal : old = b := by simpa [solve,prev] using got
    subst old
    exact PairForest.solve_exact prev

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O := by
  have encoded := PairForest.compile_poly.comp (id'.prod PairForest.deck_poly)
  have next := EUThreeSAT.computableInPolyTime_syntaxCheck.ite ((run_poly k).comp encoded) (const none)
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly PairForest.solve_poly next

end SignedNAE
end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators
