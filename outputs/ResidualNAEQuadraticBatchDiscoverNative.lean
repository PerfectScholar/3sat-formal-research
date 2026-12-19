import ResidualNAEQuadraticBatchDiscover
import ResidualNAEQuadraticBatchNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encCentres
private abbrev Ws := encList encCoupling
private abbrev R := encPair N encTerm
private abbrev Rs := encList R
private abbrev F := encFour
private abbrev S := encSpokes
abbrev encDiscovered := encPair Ns (encPair I encTerms)

private theorem liveNames_poly : ComputableInPolyTime liveNames Ws Ns := by
  let W := encCoupling
  let e := snd Ws W
  let row := cons' e.fst'.fst' (cons' e.fst'.snd' (const []))
  have namesCode := flatMapWithInput (f := fun (_ : List Coupling) e => [e.1.1,e.1.2])
    (id' (encIn := Ws)) row
  let K := encPair Ws N
  exact eraseDupsByWithInput (r := fun (_ : List Coupling) (x y : Nat) => x == y)
    namesCode (beq (fst K N).snd' (snd K N))

private theorem quarticTicket_poly : ComputableInPolyTime quarticTicket F encTerm := by
  have input : ComputableInPolyTime (fun q : Four => (q,allThree)) F (encPair F encFace) :=
    id'.prod (const allThree)
  have supportCode := key_poly.comp input
  have weightCode := numerator_poly.comp input
  have packed := supportCode.prod weightCode
  change ComputableInPolyTime (fun q : Four => (key q allThree,numerator q allThree)) F encTerm
  simpa only [Function.comp_def] using packed

private theorem centreReport_poly : ComputableInPolyTime (fun p : Nat × List Spoke => centreReport p.1 p.2)
    (encPair N S) R := by
  let ss := snd N S
  let v := fst N S
  let four := beq ((length_list encSpoke).comp ss) (const 4)
  let ok := bool_and' four (eligible_poly.comp ss)
  let computed := quarticTicket_poly.comp (atFour_poly.comp ss)
  exact ok.ite (v.prod computed) (v.prod (const ([],0)))

theorem catalogue_poly : ComputableInPolyTime catalogue Ws Rs := by
  let J := encPair Ws N
  let e := fst Ws N
  let v := snd Ws N
  have read : ComputableInPolyTime (fun p : List Coupling × Nat => spokes p.2 p.1) J S :=
    spokes_poly.comp (v.prod e)
  have payload : ComputableInPolyTime (fun p : List Coupling × Nat => (p.2,spokes p.2 p.1))
      J (encPair N S) := v.prod read
  have packed := centreReport_poly.comp payload
  have row : ComputableInPolyTime (fun p : List Coupling × Nat => centreReport p.2 (spokes p.2 p.1)) J R := by
    simpa only [Function.comp_def] using packed
  have reports := mapWithInput (f := fun (es : List Coupling) v => centreReport v (spokes v es)) liveNames_poly row
  have keep : ComputableInPolyTime (fun r : Report => r.2.2 != 0) R B :=
    bool_not.comp (beq (snd N encTerm).snd' (const 0))
  exact (filter keep).comp reports

private theorem groupMembers_poly : ComputableInPolyTime (fun p : Reports × Support => groupMembers p.1 p.2)
    (encPair Rs Ns) Ns := by
  let J := encPair Rs Ns
  let r := snd J R
  let s := (fst J R).snd'
  have hit := beq r.snd'.fst' s
  have group := filterWithInput (test := fun (p : Reports × Support) (r : Report) => r.2.1 == p.2)
    (fst Rs Ns) hit
  exact (map (fst N encTerm)).comp group

private theorem chooseKey_poly : ComputableInPolyTime chooseKey Rs (encOption Ns) := by
  let J := encPair Rs Ns
  let ts := map (snd N encTerm)
  let keys := (map (fst Ns I)).comp ts
  have unique := eraseDupsByWithInput (r := fun (_ : Reports) (x y : Support) => x == y) keys
    (beq (fst J Ns).snd' (snd J Ns))
  have sum := weightAt_poly.comp ((ts.comp (fst Rs Ns)).prod (snd Rs Ns))
  have zero : ComputableInPolyTime (fun p : Reports × Support => weightAt (p.1.map Prod.snd) p.2 == 0)
      J B := beq sum (const 0)
  exact findWithInput (test := fun (rs : Reports) s => weightAt (rs.map Prod.snd) s == 0) unique zero

theorem pickCentres_poly : ComputableInPolyTime pickCentres Ws (encOption Ns) := by
  have pick := optionMapWithInput (f := groupMembers) chooseKey_poly groupMembers_poly
  exact pick.comp catalogue_poly

theorem discover_poly : ComputableInPolyTime discover C (encOption encDiscovered) := by
  let K := encPair encEnergy Ns
  let e := fst encEnergy Ns
  let cs := snd encEnergy Ns
  have payload : ComputableInPolyTime (fun p : Energy × Centres => (p.2,p.1.2)) K (encPair Ns Ws) :=
    cs.prod e.snd'
  have reduce : ComputableInPolyTime (fun p : Energy × Centres => batchReduce (p.2,p.1.2))
      K (encOption encTerms) := batchReduce_poly.comp payload
  let m := fst K encTerms
  let target := intBin_mul' (const 8) m.fst'.fst'
  have pack : ComputableInPolyTime (fun p : (Energy × Centres) × Terms => (p.1.2,8*p.1.1.1,p.2))
      (encPair K encTerms) encDiscovered := m.snd'.prod (target.prod (snd K encTerms))
  have mapped := optionMapWithInput (f := fun (p : Energy × Centres) (ts : Terms) => (p.2,8*p.1.1,ts))
    reduce pack
  have arranged : ComputableInPolyTime (fun p : Energy × Centres =>
      (batchReduce (p.2,p.1.2)).map (fun ts => (p.2,8*p.1.1,ts))) K (encOption encDiscovered) := by
    simpa only [Function.comp_def] using mapped
  have read : ComputableInPolyTime (fun e : Energy => pickCentres e.2) encEnergy (encOption Ns) :=
    pickCentres_poly.comp (snd I Ws)
  have found := optionElimWithInput (body := fun (e : Energy) (cs : Centres) =>
    (batchReduce (cs,e.2)).map (fun ts => (cs,8*e.1,ts))) read (const (encOut := encOption encDiscovered) none) arranged
  have runEnergy : ComputableInPolyTime (fun p : CNF Nat × Energy =>
      (pickCentres p.2.2).elim none fun cs => (batchReduce (cs,p.2.2)).map (fun ts => (cs,8*p.2.1,ts)))
      (encPair C encEnergy) (encOption encDiscovered) := by
    have run := found.comp (snd C encEnergy)
    simpa only [Function.comp_def] using run
  have stages := optionElimWithInput (body := fun (_ : CNF Nat) (e : Energy) =>
    (pickCentres e.2).elim none fun cs => (batchReduce (cs,e.2)).map (fun ts => (cs,8*e.1,ts)))
    compile_poly (const (encOut := encOption encDiscovered) none) runEnergy
  apply stages.of_enc_eq
  intro f
  cases entered : compile f with
  | none => simp [discover,entered]
  | some e =>
    cases picked : pickCentres e.2 <;> simp [discover,entered,picked]
    rename_i vs
    cases batchReduce (vs,e.2) <;> rfl

#print axioms catalogue_poly
#print axioms pickCentres_poly
#print axioms discover_poly

end CanonicalResidual.NAE.QuadraticStar.Batch
