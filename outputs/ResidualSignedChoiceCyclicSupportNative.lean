import ResidualSignedChoiceCyclicSupportScan
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityRelayNative
import ResidualScopeGuardImplicationTableNative

namespace CanonicalResidual.SignedChoice.CyclicSupport

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
  (directedFormula directedFormula_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows encRows read read_poly)

set_option maxHeartbeats 1050000

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev P := encPair V G
private abbrev D := encRows
private abbrev K := encPair N V
private abbrev Q := encList K

theorem reachRows_poly : ComputableInPolyTime reachRows P D := by
  have roots := (map ((id' (encIn := N)).prod (const (encOut := B) true))).comp (fst V G)
  have reach := TwoSAT.computableInPolyTime_reach (directedFormula_poly.comp (fst P L).snd') (snd P L)
  exact mapWithInput (f := fun (g : Graph) l => (l,TwoSAT.reach (directedFormula g.2) l))
    roots ((snd P L).prod reach)

theorem supported_poly : ComputableInPolyTime supported P G := by
  let H := encPair G D
  let A := encPair H E
  let testRow := snd H E
  let target := testRow.snd'.prod (const (encOut := B) true)
  let source := testRow.fst'.prod (const (encOut := B) true)
  have query : ComputableInPolyTime (fun p : (Edges × Rows) × (Nat × Nat) => read p.1.2 (p.2.2,true)) A R :=
    read_poly.comp ((fst H E).snd'.prod target)
  have choose := filterWithInput (test := fun (p : Edges × Rows) (e : Nat × Nat) =>
      (read p.2 (e.2,true)).contains (e.1,true))
    (fst G D) (contains query source)
  exact choose.comp ((snd V G).prod reachRows_poly)

theorem alternatives_poly :
    ComputableInPolyTime (fun p : Edges × Nat => alternatives p.1 p.2) (encPair G N) V := by
  let H := encPair G N
  let root := (fst H E).snd'
  let edge := snd H E
  have picked := filterWithInput (test := fun (p : Edges × Nat) e => e.1 == p.2 && e.2 != p.2)
    (fst G N) (bool_and' (beq edge.fst' root) (ComputableInPolyTime.bne edge.snd' root))
  exact (AutarkyProfile.dedup_poly N).comp ((map (snd N N)).comp picked)

theorem groups_poly : ComputableInPolyTime groups P Q := by
  let H := encPair V G
  let elem := snd H N
  have choices := alternatives_poly.comp ((fst H N).snd'.prod elem)
  have compute := mapWithInput (f := fun (p : List Nat × Edges) v => (v,alternatives p.2 v))
    (fst V G) (elem.prod choices)
  exact compute.comp ((fst V G).prod supported_poly)

theorem overflow_poly : ComputableInPolyTime overflow Q B := by
  let size := (length_list N).comp (snd Q K).snd'
  exact anyWithInput (test := fun (_ : List (Nat × List Nat)) item => decide (1 < item.2.length))
    id' (unary_lt' (const 1) size)

theorem proposed_poly : ComputableInPolyTime proposed Q G := by
  have readHead := (ComputableInPolyTime.head? N).comp (snd N V)
  have head := optionElimWithInput
    (body := fun (_ : Nat × List Nat) value => value) readHead (fst N V) (snd K N)
  have fallback : ComputableInPolyTime (fun p : Nat × List Nat => p.2.headD p.1) K N := by
    refine head.of_enc_eq ?_
    rintro ⟨v,_ | ⟨w,tail⟩⟩ <;> rfl
  exact map ((fst N V).prod fallback)

theorem compress_poly : ComputableInPolyTime compress P (encOption G) :=
  (overflow_poly.ite (const none) ((optionSome G).comp proposed_poly)).comp groups_poly

end CanonicalResidual.SignedChoice.CyclicSupport
