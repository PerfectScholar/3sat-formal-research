import ResidualNAEQuadraticCliqueSymmetricPairSupport
import ResidualNAEQuadraticCliqueSymmetricPairNative
import ResidualProbeSharedSeedPairCoverSignedInteractionFactorNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair

open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev E := encEnergy
private abbrev Ws := encList encCoupling
private abbrev Ks := encList K
private abbrev C := encPair Ws Ks
private abbrev Q := encPair K K
private abbrev P := encPair N (encPair N (encPair N N))
private abbrev T := encPair K P
private abbrev Ts := SignedInteraction.encRows
private abbrev X := List Coupling × List Key

private theorem unary_term_poly : ComputableInPolyTime
    (fun p : List Coupling × Key => unaryTerm p.1 p.2) (encPair Ws K) T := by
  let penalty := intBin_mul' (const (-2)) lock_poly
  let no := intBin_toNat.comp (intBin_neg.comp penalty)
  let yes := intBin_toNat.comp penalty
  let v := (snd Ws K).fst'
  exact (v.prod v).prod (no.prod ((const 0).prod ((const 0).prod yes)))

private theorem bond_term_poly : ComputableInPolyTime
    (fun p : List Coupling × (Key × Key) => bondTerm p.1 p.2) (encPair Ws Q) T := by
  let d := intBin_sub' parallel_poly crossed_poly
  let w := binary_mul' (const 2) (intBin_natAbs.comp d)
  let pq := snd Ws Q
  exact (pq.fst'.fst'.prod pq.snd'.fst').prod (w.prod (w.prod (w.prod (const 0))))

theorem terms_poly : ComputableInPolyTime (fun p : X => supportTerms p.1 p.2) C Ts := by
  let one := unary_term_poly.comp ((fst C K).fst'.prod (snd C K))
  let two := bond_term_poly.comp ((fst C Q).fst'.prod (snd C Q))
  let ps := snd Ws Ks
  let unary := mapWithInput (f := fun (p : X) (q : Key) => unaryTerm p.1 q) ps one
  let binary := mapWithInput (f := fun (p : X) (pq : Key × Key) => bondTerm p.1 pq)
    ((pairs_poly K).comp ps) two
  exact listAppend' unary binary

theorem baseline_poly : ComputableInPolyTime baseline Ts N :=
  binary_sum.comp (map (snd K P).fst')

theorem support_check_poly : ComputableInPolyTime (fun p : X => supportCheck p.1 p.2) C encBool :=
  binary_le' (baseline_poly.comp terms_poly) (SignedInteraction.prepared_price_poly.comp terms_poly)

def recognizeBySupport := recognizeWith supportCheck

theorem recognize_by_support_exact {e q : Energy} (hit : recognizeBySupport e = some q) :
    Feasible q ↔ Feasible e :=
  recognize_with_exact (fun es _ nd safe a => support_check_sound es nd safe a) hit

theorem recognize_by_support_poly : ComputableInPolyTime recognizeBySupport E (encOption E) :=
  recognize_with_poly support_check_poly

def retractBySupport (e : Energy) : Energy := (recognizeBySupport e).getD e

theorem retract_by_support_exact (e : Energy) : Feasible (retractBySupport e) ↔ Feasible e := by
  cases hit : recognizeBySupport e with
  | none => simp only [retractBySupport,hit,Option.getD_none]
  | some q => simpa only [retractBySupport,hit,Option.getD_some] using recognize_by_support_exact hit

theorem retract_by_support_poly : ComputableInPolyTime retractBySupport E E := by
  have route := optionElimWithInput (body := fun (_ : Energy) q => q) recognize_by_support_poly
    (id' (encIn := E)) (snd E E)
  exact route.of_enc_eq (fun e => by cases hit : recognizeBySupport e <;> simp [retractBySupport,hit])

#print axioms support_check_poly
#print axioms recognize_by_support_exact
#print axioms recognize_by_support_poly
#print axioms retract_by_support_exact
#print axioms retract_by_support_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair
