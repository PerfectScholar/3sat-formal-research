import ResidualNAEQuadraticCliqueGaugeEntry
import ResidualNAEQuadraticCliqueCompilerReachNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption B

private theorem checks_poly : ComputableInPolyTime (fun p : Bool × List Coupling => checks p.1 p.2)
    (encPair B Ws) ParityCore.encPins := by
  let C := encPair B Ws
  let negative := (fst C W).fst'
  let r := snd C W
  let bit := beq (intBin_lt' (const 0) r.snd') negative
  exact mapWithInput (f := fun (p : Bool × List Coupling) r => (r.1,demand p.1 r)) (snd B Ws) (r.fst'.prod bit)

theorem switchable_poly : ComputableInPolyTime (fun p : Bool × List Coupling => switchable p.1 p.2)
    (encPair B Ws) B := ParityCore.pins_solver_poly.comp checks_poly

theorem magnitudes_poly : ComputableInPolyTime magnitudes Ws Ws :=
  map ((fst encKey I).prod (intBin_natCast.comp (intBin_natAbs.comp (snd encKey I))))

attribute [local irreducible] switchable Scaled.fastCanonical

theorem signed_canonical_poly : ComputableInPolyTime (fun p : Nat × Energy => signedCanonical p.1 p.2)
    (encPair U E) O := by
  let e := snd U E
  let es := e.snd'
  let yesNeg := switchable_poly.comp ((const true).prod es)
  let yesPos := switchable_poly.comp ((const false).prod es)
  let minimum := intBin_le' (Budget.floor_poly.comp es) e.fst'
  let magnitudeEnergy := e.fst'.prod (magnitudes_poly.comp es)
  let decidePos := Scaled.fast_canonical_poly.comp ((fst U E).prod magnitudeEnergy)
  exact yesNeg.ite ((optionSome B).comp minimum) (yesPos.ite decidePos (const none))

theorem fast_poly : ComputableInPolyTime (fun p : Nat × Energy => fast p.1 p.2) (encPair U E) O :=
  signed_canonical_poly.comp ((fst U E).prod (normalize_poly.comp (snd U E)))

theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let P := encPair encCNF E
  let e := snd encCNF E
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let initial := fast_poly.comp ((size.comp (fst encCNF E)).prod e)
  let remainder := (Recover.run_poly 1).comp e
  have both := optionElimWithInput (body := fun (_ : CNF Nat × Energy) b => some b)
    initial remainder ((optionSome B).comp (snd P B))
  have dispatch : ComputableInPolyTime (fun p : CNF Nat × Energy =>
      (fast p.1.length p.2).orElse (fun _ => Recover.run 1 p.2)) P O :=
    both.of_enc_eq (fun p => by cases h : fast p.1.length p.2 <;> simp [h])
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e =>
    (fast f.length e).orElse (fun _ => Recover.run 1 e)) compile_poly (const none) dispatch
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms switchable_poly
#print axioms signed_canonical_poly
#print axioms fast_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Gauge
