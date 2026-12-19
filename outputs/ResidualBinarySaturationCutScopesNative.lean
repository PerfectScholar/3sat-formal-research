
import ResidualBinarySaturationCutScopes
import ResidualTwoTerminalNative
import ResidualChainMatchingLayoutNative

namespace CanonicalResidual.LocalBinary.CutScopes

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open RelationalPorts (Lit)
open ChainMatching.Layout (sameLits sameLits_poly)

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev A := encPair C R
private abbrev I := encPair A N
private abbrev J := encPair C Ns

private theorem cut_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => cut p.1 p.2) A C :=
  filterWithInput (fst C R) (bool_not.comp
    (sameLits_poly.comp ((snd A R).prod (fst A R).snd')))

private theorem avoid_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => avoid p.1 p.2)
    (encPair R N) N := by
  let base := encPair R N
  let x := fst base L
  let l := snd base L
  let found := findWithInput (test := fun (p : Clause Nat × Nat) (l : Lit) => l.1 != p.2)
    (fst R N) (bool_not.comp (beq l.fst' x.snd'))
  exact (fst N B).comp (optionGetDWithInput found ((snd R N).prod (const false)))

private theorem names_poly (k : Nat) :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Nat => names k p.1.1 p.1.2 p.2) I Ns := by
  let a := fst A N
  let seed := snd A N
  let block := avoid_poly.comp (a.snd'.prod seed)
  exact (TwoTerminal.flood_poly k).comp ((cut_poly.comp a).prod ((block.prod block).prod seed))

private theorem sealed_poly : ComputableInPolyTime
    (fun p : CNF Nat × List Nat => sealed p.1 p.2) J B := by
  let x := fst J R
  let r := snd J R
  let y := fst (encPair J R) L
  let l := snd (encPair J R) L
  have each := allWithInput (test := fun (p : (CNF Nat × List Nat) × Clause Nat) (l : Lit) =>
    p.1.2.contains l.1) r (contains y.fst'.snd' l.fst')
  exact allWithInput (test := fun (p : CNF Nat × List Nat) r => r.all (fun l => p.2.contains l.1))
    TwoTerminal.localRows_poly each

private theorem checked_poly (k : Nat) :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Nat => checked k p.1.1 p.1.2 p.2) I B := by
  let a := fst A N
  let seed := snd A N
  let block := avoid_poly.comp (a.snd'.prod seed)
  let rest := cut_poly.comp a
  let scope := names_poly k
  let list := (CNF.computableInPolyTime_distinctVars N).comp rest
  let size := (length_list N).comp scope
  let cap := unary_le.comp (size.prod (const (encOut := encUnary) k))
  let sealedCheck := sealed_poly.comp (rest.prod scope)
  have engine := bool_and' (bool_and' (bool_not.comp (beq seed block)) (contains list seed))
    (bool_and' cap sealedCheck)
  exact engine.of_enc_eq (fun _ => rfl)

private theorem markAt_poly (k : Nat) :
    ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Lit => markAt k p.1.1 p.1.2 p.2)
      (encPair A L) Ns := by
  let request : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Lit => (p.1,p.2.1)) (encPair A L) I :=
    (fst A L).prod (snd A L).fst'
  let condition := (checked_poly k).comp request
  let accept := (names_poly k).comp request
  have engine := condition.ite accept (const (encOut := Ns) [])
  exact engine.of_enc_eq (fun _ => rfl)

theorem marks_poly (k : Nat) : ComputableInPolyTime (marks k) C Ns := by
  have here : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.2.flatMap (markAt k p.1 p.2)) A Ns :=
    ((flatten N).comp (mapWithInput
      (f := fun (p : CNF Nat × Clause Nat) (l : Lit) => markAt k p.1 p.2 l)
      (snd C R) (markAt_poly k))).of_enc_eq (fun _ => by simp [List.flatMap_def])
  have out := (flatten N).comp (mapWithInput
    (f := fun (f : CNF Nat) (r : Clause Nat) => r.flatMap (markAt k f r)) id' here)
  exact out.of_enc_eq (fun _ => by simp [marks,List.flatMap_def])

#print axioms marks_poly

end CanonicalResidual.LocalBinary.CutScopes
