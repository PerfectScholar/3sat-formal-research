import ResidualNAEQuadraticCliqueSymmetricPairJointWire
import ResidualNAEQuadraticCliqueSymmetricPairJointAlgebra
import ResidualNAEQuadraticCliqueSymmetricPairPinnedNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryProfile (Spin)

set_option maxHeartbeats 325000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

abbrev encSpin := encFinEnum Spin
abbrev encJob := encPair encKey encSpin
abbrev encJobs := encList encJob
abbrev encLoad := encPair encKey encIntBin
abbrev encLoads := encList encLoad

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Q := encPair K K
private abbrev Ks := encList K
private abbrev Ws := encList encCoupling
private abbrev Els := encPair N I
private abbrev Rows := encList Els
private abbrev As := encPair Ws encJobs
private abbrev JS := List Coupling × Jobs
private abbrev WsP := encPair As K

private theorem penalty_poly : ComputableInPolyTime
    (fun p : List Coupling × Key => penalty p.1 p.2) (encPair Ws K) I :=
  intBin_mul' (const (-2)) lock_poly

private theorem bias_poly : ComputableInPolyTime
    (fun p : List Coupling × (Key × Key) => bias p.1 p.2.1 p.2.2) (encPair Ws Q) I :=
  intBin_sub' parallel_poly crossed_poly

private theorem signed_poly : ComputableInPolyTime TernaryProfile.signed encSpin I := .of_finite _

private theorem weight_poly : ComputableInPolyTime (fun p : JS × Key => weight p.1.1 p.1.2 p.2) WsP I := by
  let data := (fst WsP encJob).fst'
  let q := (fst WsP encJob).snd'
  let job := snd WsP encJob
  let b := bias_poly.comp (data.fst'.prod (job.fst'.prod q))
  let z := signed_poly.comp job.snd'
  have factors := mapWithInput (encB := I) (f := fun (p : JS × Key) (j : Key × Spin) =>
    bias p.1.1 j.1 p.2*TernaryProfile.signed j.2) (fst As K).snd' (intBin_mul' b z)
  exact (intBin_sum.comp factors).of_enc_eq (fun _ => rfl)

attribute [local irreducible] weight in
set_option maxHeartbeats 680000 in
theorem loads_poly : ComputableInPolyTime (fun p : JS × List Key => loads p.1.1 p.1.2 p.2)
    (encPair As Ks) encLoads := by
  let P := encPair As Ks
  let r := snd P K
  have args : ComputableInPolyTime (fun p : (JS × List Key) × Key => (p.1.1,p.2))
      (encPair P K) WsP := (fst P K).fst'.prod r
  change ComputableInPolyTime (fun p : JS × List Key =>
    p.2.map (fun q => (q,weight p.1.1 p.1.2 q))) P encLoads
  exact mapWithInput (encIn := P) (encA := K) (encB := encLoad)
    (f := fun (p : JS × List Key) (r : Key) => (r,weight p.1.1 p.1.2 r))
    (snd As Ks) (r.prod (weight_poly.comp args))

private theorem taps_poly : ComputableInPolyTime taps encLoads Rows := by
  let r := snd encLoads encLoad
  let left := r.fst'.fst'.prod r.snd'
  let right := r.fst'.snd'.prod (const (encOut := I) 0)
  exact flatMapWithInput (f := fun (_ : Loads) (l : Key × Int) => [(l.1.1,l.2),(l.1.2,0)])
    (id' (encIn := encLoads)) (cons' left (cons' right (const [])))

private theorem install_poly : ComputableInPolyTime
    (fun p : List Coupling × (Nat × List (Nat × Int)) => install p.1 p.2.1 p.2.2)
    (encPair Ws (encPair N Rows)) Ws := by
  let P := encPair Ws (encPair N Rows)
  let head := (fst P Els).snd'.fst'
  let r := snd P Els
  let key := edge_poly.comp (head.prod r.fst')
  let xs := mapWithInput
    (f := fun (p : List Coupling × (Nat × List (Nat × Int))) (t : Nat × Int) => uniformRow t.2 (p.2.1,t.1))
    (snd Ws (encPair N Rows)).snd' (key.prod r.snd')
  exact listAppend' xs (fst Ws (encPair N Rows))

theorem set_fields_poly : ComputableInPolyTime
    (fun p : List Coupling × (Key × Loads) => setFields p.1 p.2.1 p.2.2)
    (encPair Ws (encPair K encLoads)) Ws := by
  let data := snd Ws (encPair K encLoads)
  exact install_poly.comp ((fst Ws (encPair K encLoads)).prod
    (data.fst'.fst'.prod (taps_poly.comp data.snd')))

private theorem choice_poly : ComputableInPolyTime (fun p : Jobs × Key => choice p.1 p.2)
    (encPair encJobs K) encSpin := by
  let P := encPair encJobs K
  let test := beq (snd P encJob).fst' (fst P encJob).snd'
  let found := findWithInput (test := fun (p : Jobs × Key) (r : Key × Spin) => r.1 == p.2)
    (fst encJobs K) test
  have result := optionElimWithInput (body := fun (_ : Jobs × Key) (r : Key × Spin) => r.2)
    found (const (encOut := encSpin) 0) (snd P encJob).snd'
  exact result.of_enc_eq (fun p => by unfold choice; cases p.1.find? _ <;> rfl)

theorem fixed_cost_poly : ComputableInPolyTime (fun p : JS => fixedCost p.1 p.2) As I := by
  let ps := (map (fst K encSpin)).comp (snd Ws encJobs)
  let data := fst As K
  let v := snd As K
  let z := signed_poly.comp (choice_poly.comp (data.snd'.prod v))
  let dia := penalty_poly.comp (data.fst'.prod v)
  let dc := intBin_mul' dia (intBin_mul' z z)
  have diag : ComputableInPolyTime (fun p : JS × Key =>
      penalty p.1.1 p.2*(TernaryProfile.signed (choice p.1.2 p.2))^2) (encPair As K) I :=
    dc.of_enc_eq (fun _ => by simp only [pow_two,Function.comp_apply])
  let internal := mapWithInput (f := fun (p : JS) q => penalty p.1 q*(TernaryProfile.signed (choice p.2 q))^2)
    ps diag
  let ctx := fst As Q
  let pq := snd As Q
  let left := signed_poly.comp (choice_poly.comp (ctx.snd'.prod pq.fst'))
  let right := signed_poly.comp (choice_poly.comp (ctx.snd'.prod pq.snd'))
  let b := bias_poly.comp (ctx.fst'.prod pq)
  let value := intBin_mul' (intBin_mul' (intBin_mul' (const 2) b) left) right
  let external := mapWithInput (f := fun (p : JS) (pq : Key × Key) =>
    2*bias p.1 pq.1 pq.2*TernaryProfile.signed (choice p.2 pq.1)*TernaryProfile.signed (choice p.2 pq.2))
    ((pairs_poly K).comp ps) value
  exact (intBin_add' (intBin_sum.comp internal) (intBin_sum.comp external)).of_enc_eq (fun _ => rfl)

#print axioms loads_poly
#print axioms set_fields_poly
#print axioms fixed_cost_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
