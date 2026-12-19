import ResidualUnitBankAdaptiveSharedGateMajorityPocket

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)

set_option maxHeartbeats 550000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev T := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C N
private abbrev J := encPair Q N

theorem count_poly (b : Bool) : ComputableInPolyTime (fun p : Clause Nat × Nat => count p.1 p.2 b)
    (encPair R N) encUnary := by
  let job := encPair R N
  let root := (fst job T).snd'
  let lit := snd job T
  have same := beq lit (root.prod (const b))
  have kept := filterWithInput (test := fun (p : Clause Nat × Nat) l => l == (p.2,b)) (fst R N) same
  exact (length_list T).comp kept

theorem favor_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => favor p.1 p.2) (encPair R N) B :=
  unary_lt' (count_poly false) (count_poly true)

theorem majority_poly : ComputableInPolyTime majority C K := by
  let ctx := encPair C R
  let f := fst C R
  have test : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Nat => favor p.1.2 p.2)
      (encPair ctx N) B := favor_poly.comp (((fst ctx N).snd').prod (snd ctx N))
  have marked : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.distinctVars.filter (favor p.2)) ctx K :=
    filterWithInput (test := fun (p : CNF Nat × Clause Nat) v => favor p.2 v)
      ((CNF.computableInPolyTime_distinctVars N).comp f) test
  exact (marked.comp (id'.prod (flatten T))).of_enc_eq (g := majority) (fun _ => rfl)

private theorem covers_poly :
    ComputableInPolyTime (fun p : (Names × Names) × Clause Nat => covers p.1.1 p.1.2 p.2)
      (encPair (encPair K K) R) B := by
  let ctx := encPair (encPair K K) R
  let saved := fst ctx T
  let lit := snd ctx T
  have privateName := contains saved.fst'.fst' lit.fst'
  have goodSign := beq (contains saved.fst'.snd' lit.fst') lit.snd'
  exact anyWithInput (snd (encPair K K) R) (bool_and' privateName goodSign)

theorem certify_poly : ComputableInPolyTime (fun p : CNF Nat × Names => certify p.1 p.2) (encPair C K) B := by
  let ctx := encPair C (encPair K K)
  have body := TwoTerminal.localRows_poly
  have build : ComputableInPolyTime (fun p : CNF Nat × Names =>
      let f := TwoTerminal.localRows p.1 p.2
      (f,(p.2,majority f))) (encPair C K) ctx :=
    body.prod ((snd C K).prod (majority_poly.comp body))
  have seen := covers_poly.comp (((fst ctx R).snd').prod (snd ctx R))
  have check : ComputableInPolyTime (fun p : CNF Nat × (Names × Names) =>
      p.1.all (covers p.2.1 p.2.2)) ctx B := allWithInput (fst C (encPair K K)) seen
  exact (check.comp build).of_enc_eq (g := fun p : CNF Nat × Names => certify p.1 p.2) (fun _ => rfl)

theorem pocket_poly : ComputableInPolyTime pocket J K := by
  let info := fst Q N
  have arms := NeutralPart.neighbors_poly.comp (info.fst'.prod (snd Q N))
  have test := bool_not.comp (beq (snd J N) (fst J N).fst'.snd')
  exact filterWithInput (test := fun (p : Trial) v => v != p.1.2) arms test

theorem offer_poly : ComputableInPolyTime (fun p : Trial => offer p.1 p.2) J KS := by
  have yes := certify_poly.comp ((fst Q N).fst'.prod pocket_poly)
  exact yes.ite (cons' pocket_poly (const ([] : List Names))) (const [])

theorem atPort_poly : ComputableInPolyTime atPort Q KS :=
  flatMapWithInput (f := offer) ((CNF.computableInPolyTime_distinctVars N).comp (fst C N)) offer_poly

theorem areas_poly : ComputableInPolyTime areas C KS :=
  flatMapWithInput (f := fun f r => atPort (f,r)) (CNF.computableInPolyTime_distinctVars N) atPort_poly

theorem contract_poly : ComputableInPolyTime contract C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp areas_poly))

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (RelaxationClosure.run_poly.comp contract_poly) RelaxationClosure.run_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket
