import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyProject

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (TallyRow encVector encTallyRow)
open CliqueBalance.Recover.Scaled (reach_poly)
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev Ns := encList N
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev X := encPair Ns V
private abbrev R := encPair U V
private abbrev A := encPair (encPair Is Is) I
abbrev encQuery := encPair U (encPair T Ns)

theorem mass_poly : ComputableInPolyTime mass V N := binary_sum.comp Reach.magnitudes_poly
theorem names_poly : ComputableInPolyTime names V Ns := map (fst N I)

theorem public_poly : ComputableInPolyTime (fun q : List Nat×Vector=>publicPart q.1 q.2) X V :=
  filterWithInput (test:=fun (q : List Nat×Vector) (p : Weight)=>q.1.contains p.1)
    (snd Ns V) (contains (fst X W).fst' (snd X W).fst')

theorem hidden_poly : ComputableInPolyTime (fun q : List Nat×Vector=>hidden q.1 q.2) X V :=
  filterWithInput (test:=fun (q : List Nat×Vector) (p : Weight)=> !q.1.contains p.1)
    (snd Ns V) (bool_not.comp (contains (fst X W).fst' (snd X W).fst'))

theorem reachable_poly : ComputableInPolyTime (fun q : Nat×Vector=>reachable q.1 q.2) R Is := by
  let indices := (map unary_to_binary).comp (unary_range' (unary_add' (fst U V) (const 1)))
  have box' : ComputableInPolyTime (fun q : Nat×Vector=>List.range (q.1+1)) R Ns :=
    indices.of_enc_eq (fun _=>by simp)
  let ws := Reach.magnitudes_poly.comp (snd U V)
  let sums := reach_poly.comp (box'.prod ws)
  let weight := intBin_natCast.comp (mass_poly.comp (fst R N).snd')
  let s := intBin_natCast.comp (snd R N)
  exact mapWithInput (f:=fun (q : Nat×Vector) (s : Nat)=>2*(s:Int)-(mass q.2:Int)) sums
    (intBin_sub' (intBin_mul' (const 2) s) weight)

theorem box_poly : ComputableInPolyTime box U Is := by
  let indices := (map unary_to_binary).comp (unary_range' (unary_add' (unary_mul' (const 2) id') (const 1)))
  have range' : ComputableInPolyTime (fun n : Nat=>List.range (2*n+1)) U Ns :=
    indices.of_enc_eq (fun _=>by simp)
  let cap := intBin_natCast.comp (unary_to_binary.comp (fst U N))
  exact mapWithInput (f:=fun (n i : Nat)=>(i:Int)-(n:Int)) range'
    (intBin_sub' (intBin_natCast.comp (snd U N)) cap)

theorem accepts_poly : ComputableInPolyTime (fun q : (List Int×List Int)×Int=>accepts q.1.1 q.1.2 q.2) A B := by
  let ctx := fst A I
  exact anyWithInput (test:=fun (q : (List Int×List Int)×Int) h=>q.1.1.contains (q.2+h))
    (fst (encPair Is Is) I).snd' (contains ctx.fst'.fst' (intBin_add' ctx.snd' (snd A I)))

attribute [local irreducible] accepts in
theorem projected_domain_poly : ComputableInPolyTime
    (fun q : Nat×TallyRow×List Nat=>projectedDomain q.1 q.2.1 q.2.2) encQuery Is := by
  let cap := fst U (encPair T Ns)
  let r := (snd U (encPair T Ns)).fst'
  let ns := (snd U (encPair T Ns)).snd'
  let hide := hidden_poly.comp (ns.prod r.fst')
  let reach := reachable_poly.comp (cap.prod hide)
  let data := (r.snd'.prod reach).prod (box_poly.comp cap)
  let D := encPair (encPair Is Is) Is
  let test := accepts_poly.comp ((fst D I).fst'.prod (snd D I))
  let select := filterWithInput (test:=fun (q : (List Int×List Int)×List Int) z=>accepts q.1.1 q.1.2 z)
    (snd (encPair Is Is) Is) test
  exact select.comp data

theorem project_poly : ComputableInPolyTime (fun q : Nat×TallyRow×List Nat=>project q.1 q.2.1 q.2.2) encQuery T := by
  let r := (snd U (encPair T Ns)).fst'
  let ns := (snd U (encPair T Ns)).snd'
  exact (public_poly.comp (ns.prod r.fst')).prod projected_domain_poly

#print axioms reachable_poly
#print axioms box_poly
#print axioms projected_domain_poly
#print axioms project_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyProject
