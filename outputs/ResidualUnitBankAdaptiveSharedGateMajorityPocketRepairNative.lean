import ResidualUnitBankAdaptiveSharedGateMajorityPocketRepair

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open MajorityPocket (Trial Query pocket)

set_option maxHeartbeats 550000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C N
private abbrev J := encPair Q N
private abbrev V := encPair K K
private abbrev P := encPair C K
private abbrev S := encPair C V

theorem project_poly : ComputableInPolyTime (fun p : Names × Clause Nat => project p.1 p.2) (encPair K R) R := by
  let ctx := encPair K R
  have used := contains (fst ctx L).fst' (snd ctx L).fst'
  exact filterWithInput (test := fun (p : Names × Clause Nat) l => p.1.contains l.1) (snd K R) used

private theorem project_rows_poly : ComputableInPolyTime
    (fun p : CNF Nat × Names => p.1.map (project p.2)) P C := by
  have mapRow : ComputableInPolyTime (fun p : (CNF Nat × Names) × Clause Nat => project p.1.2 p.2)
      (encPair P R) R := project_poly.comp ((fst P R).snd'.prod (snd P R))
  exact mapWithInput (f := fun (p : CNF Nat × Names) (r : Clause Nat) => project p.2 r) (fst C K) mapRow

theorem misses_poly : ComputableInPolyTime (fun p : CNF Nat × Names => misses p.1 p.2) P C := by
  have yes : ComputableInPolyTime (fun p : (CNF Nat × Names) × Clause Nat => p.2.eval p.1.2.contains)
      (encPair P R) B :=
    Clause.computableInPolyTime_eval (snd P R) (contains (fst (encPair P R) N).fst'.snd' (snd (encPair P R) N))
  have no : ComputableInPolyTime (fun p : (CNF Nat × Names) × Clause Nat => !p.2.eval p.1.2.contains)
      (encPair P R) B := bool_not.comp yes
  exact filterWithInput (test := fun (p : CNF Nat × Names) (c : Clause Nat) => !c.eval p.2.contains) (fst C K) no

theorem prepare_poly : ComputableInPolyTime (fun p : Problem => prepare p.1 p.2) P S := by
  have localPart := TwoTerminal.localRows_poly
  have data : ComputableInPolyTime (fun p : Problem =>
      let rows := TwoTerminal.localRows p.1 p.2
      (rows.map (project p.2),MajorityPocket.majority rows)) P P :=
    (project_rows_poly.comp (localPart.prod (snd C K))).prod (MajorityPocket.majority_poly.comp localPart)
  have changes := (CNF.computableInPolyTime_distinctVars N).comp misses_poly
  have pack : ComputableInPolyTime (fun p : Problem => (p.1,p.2,(misses p.1 p.2).distinctVars)) P S :=
    (fst C K).prod ((snd C K).prod changes)
  exact (pack.comp data).of_enc_eq (g := fun p : Problem => prepare p.1 p.2) (fun _ => rfl)

private theorem fixed_true_poly : ComputableInPolyTime (fun p : (Names × Names) × Literal Nat =>
    fixedTrue p.1.1 p.1.2 p.2) (encPair V L) B := by
  let votes := fst V L
  let lit := snd V L
  have frozen := bool_not.comp (contains votes.snd' lit.fst')
  exact bool_and' frozen (beq (contains votes.fst' lit.fst') lit.snd')

private theorem fixed_row_poly : ComputableInPolyTime (fun p : Plan × Clause Nat =>
    p.2.any (fixedTrue p.1.2.1 p.1.2.2)) (encPair S R) B := by
  let ctx := encPair S R
  have lit := fixed_true_poly.comp ((fst ctx L).fst'.snd'.prod (snd ctx L))
  exact anyWithInput (snd S R) lit

theorem trim_poly : ComputableInPolyTime trim S C := by
  have pendingTest : ComputableInPolyTime (fun p : Plan × Clause Nat => !(p.2.any (fixedTrue p.1.2.1 p.1.2.2)))
      (encPair S R) B := bool_not.comp fixed_row_poly
  have pending : ComputableInPolyTime
      (fun p : Plan => p.1.filter (fun r => !(r.any (fixedTrue p.2.1 p.2.2)))) S C :=
    filterWithInput (test := fun (p : Plan) (r : Clause Nat) => !(r.any (fixedTrue p.2.1 p.2.2))) (fst C V) pendingTest
  exact (project_rows_poly.comp (pending.prod (snd C V).snd')).of_enc_eq (g := trim) (fun _ => rfl)

theorem check_poly : ComputableInPolyTime (fun p : Problem => check p.1 p.2) P B := by
  have checkBinary : ComputableInPolyTime (fun f : CNF Nat =>
      if BinaryCells.binary f then TwoSAT.solve f else false) C B :=
    BinaryCells.binary_poly.ite TwoSAT.computableInPolyTime_solve (const false)
  exact (checkBinary.comp (trim_poly.comp prepare_poly)).of_enc_eq
    (g := fun p : Problem => check p.1 p.2) (fun _ => rfl)

private theorem compose_poly : ComputableInPolyTime
    (fun p : (Names × Names × Names) × Nat => compose p.1.1 p.1.2.1 p.1.2.2.contains p.2)
    (encPair (encPair K V) N) B := by
  let p := fst (encPair K V) N
  let v := snd (encPair K V) N
  exact (contains p.snd'.fst' v).ite (contains p.snd'.snd' v) (contains p.fst' v)

theorem witness_poly : ComputableInPolyTime (fun p : Problem => witness p.1 p.2) P K := by
  let ctx := encPair K (encPair K V)
  have start : ComputableInPolyTime (fun p : Problem => (p.2,prepare p.1 p.2)) P (encPair K S) :=
    (snd C K).prod prepare_poly
  have plan := snd K S
  have found := BinaryFrameMonomials.center_poly.comp (trim_poly.comp plan)
  have package : ComputableInPolyTime (fun p : Names × Plan =>
      (p.1,p.2.2.1,p.2.2.2,BinaryFrameMonomials.center (trim p.2))) (encPair K S) ctx :=
    (fst K S).prod (plan.snd'.fst'.prod (plan.snd'.snd'.prod found))
  have decideName : ComputableInPolyTime (fun p : (Names × (Names × Names × Names)) × Nat =>
      compose p.1.2.1 p.1.2.2.1 p.1.2.2.2.contains p.2) (encPair ctx N) B :=
    compose_poly.comp ((fst ctx N).snd'.prod (snd ctx N))
  have write : ComputableInPolyTime (fun p : Names × (Names × Names × Names) =>
      p.1.filter (compose p.2.1 p.2.2.1 p.2.2.2.contains)) ctx K :=
    filterWithInput (test := fun (p : Names × (Names × Names × Names)) v =>
      compose p.2.1 p.2.2.1 p.2.2.2.contains v) (fst K (encPair K V)) decideName
  exact (write.comp (package.comp start)).of_enc_eq (g := fun p : Problem => witness p.1 p.2) (fun _ => rfl)

theorem offer_poly : ComputableInPolyTime (fun p : Trial => offer p.1 p.2) J KS := by
  have yes := check_poly.comp ((fst Q N).fst'.prod MajorityPocket.pocket_poly)
  exact yes.ite (cons' MajorityPocket.pocket_poly (const ([] : List Names))) (const [])

theorem atPort_poly : ComputableInPolyTime atPort Q KS :=
  flatMapWithInput (f := offer) ((CNF.computableInPolyTime_distinctVars N).comp (fst C N)) offer_poly

theorem areas_poly : ComputableInPolyTime areas C KS :=
  flatMapWithInput (f := fun f r => atPort (f,r)) (CNF.computableInPolyTime_distinctVars N) atPort_poly

theorem contract_poly : ComputableInPolyTime contract C C :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp areas_poly))

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  BinaryTorsoPath.Mixed.orElse_poly (RelaxationClosure.run_poly.comp contract_poly) MajorityPocket.run_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair
