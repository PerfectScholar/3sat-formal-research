import ResidualNAEQuadraticCliqueEntry
import ResidualNAEQuadraticCliquePartition
import ResidualNAEQuadraticPaidCoreNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 1950000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Ns := encList N
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev V := encPair N N
private abbrev Vs := encList V

private theorem tails_poly {α : Type} (A : α ↪ List Bool) :
    ComputableInPolyTime tails (encList A) (encList (encPair A (encList A))) := by
  let R := encList A
  let Idx := encPair A U
  let src := fst R Idx
  let row := snd R Idx
  let later := listDropWithInput src (unary_add' row.snd' (const 1))
  exact mapWithInput (f := fun (xs : List α) p => (p.1,xs.drop (p.2+1)))
    (zipIdx A) (row.fst'.prod later)

theorem pairs_poly {α : Type} (A : α ↪ List Bool) :
    ComputableInPolyTime pairs (encList A) (encList (encPair A A)) := by
  let R := encList A
  let Pair := encPair A R
  let row := fst Pair A
  have attach : ComputableInPolyTime (fun p : α × List α => p.2.map (p.1, ·)) Pair (encList (encPair A A)) :=
    mapWithInput (snd A R) (row.fst'.prod (snd Pair A))
  exact flatMapWithInput (f := fun (_ : List α) (p : α × List α) => p.2.map (p.1, ·))
    (tails_poly A) (attach.comp (snd R Pair))

theorem edge_poly : ComputableInPolyTime (fun p : Key => edge p.1 p.2) encKey encKey :=
  binary_le.ite_decide id' ((snd N N).prod (fst N N))

theorem uniform_poly :
    ComputableInPolyTime (fun p : List Nat × Int => uniform p.1 p.2) (encPair Ns I) Ws := by
  let D := encPair Ns I
  have joined := (pairs_poly N).comp (fst Ns I)
  have emit := (edge_poly.comp (snd D encKey)).prod (fst D encKey).snd'
  exact mapWithInput (f := fun (p : List Nat × Int) q => uniformRow p.2 q) joined emit

theorem live_poly : ComputableInPolyTime liveNames Ws Ns := by
  let r := snd Ws W
  have ends := cons' r.fst'.fst' (cons' r.fst'.snd' (const []))
  have emit := flatMapWithInput (f := fun (_ : List Coupling) r => [r.1.1,r.1.2])
    (id' (encIn := Ws)) ends
  let X := encPair Ws N
  exact eraseDupsByWithInput (r := fun (_ : List Coupling) (x y : Nat) => x == y)
    emit (beq (fst X N).snd' (snd X N))

private theorem request_poly : ComputableInPolyTime (fun p : Energy × (Int × List Nat) =>
    request p.1 p.2.1 p.2.2) (encPair E (encPair I Ns)) (encOption B) := by
  let Q := encPair I Ns
  let D := encPair E Q
  let e := fst E Q
  let p := snd E Q
  let coeff := p.fst'
  let vars := p.snd'
  let template := uniform_poly.comp (vars.prod coeff)
  let check := let target := fst D W; contains (template.comp target) (snd D W)
  have covered := allWithInput (test := fun (p : Energy × (Int × List Nat)) r =>
    (uniform p.2.2 p.2.1).contains r) e.snd' check
  let size := length_list_binary W
  let fits := bool_and' (bool_and' (intBin_le' (const 0) coeff)
    (beq (size.comp e.snd') (size.comp template))) covered
  let half := binary_div' ((length_list_binary N).comp vars) (const 2)
  let optimum := intBin_neg.comp (intBin_mul' coeff (intBin_natCast.comp half))
  exact fits.ite ((optionSome B).comp (intBin_le' optimum e.fst')) (const none)

theorem fast_poly : ComputableInPolyTime fast E (encOption B) := by
  let es := snd I Ws
  have head := listHeadDWithInput es (const (((0,0),1) : Coupling))
  let coeff := (snd encKey I).comp head
  have single := request_poly.comp (id'.prod (coeff.prod (live_poly.comp es)))
  have start : ComputableInPolyTime Budget.normalize E E :=
    Budget.transport_poly.comp ((const []).prod id')
  exact single.comp start

theorem run_poly : ComputableInPolyTime run E (encOption B) := by
  have slow : ComputableInPolyTime PaidCore.run E (encOption B) :=
    Alternating.finish_poly.comp PaidCore.close_poly
  have answer := optionElimWithInput (body := fun (_ : Energy) b => some b)
    fast_poly slow ((optionSome B).comp (snd E B))
  exact answer.of_enc_eq (fun e => by cases h : fast e <;> simp [run,h])

theorem solve_poly : ComputableInPolyTime solve encCNF (encOption B) := by
  have result := optionElimWithInput (body := fun (_ : CNF Nat) e => run e)
    compile_poly (const none) (run_poly.comp (snd encCNF E))
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

private theorem indexed_poly : ComputableInPolyTime indexed Ns Vs := by
  have tag := (unary_to_binary.comp (snd N U)).prod (fst N U)
  exact (map tag).comp (zipIdx N)

private theorem weightedRow_poly :
    ComputableInPolyTime weightedRow (encPair V V) W := by
  let x := fst V V
  let y := snd V V
  let k := edge_poly.comp (x.fst'.prod y.fst')
  let c := intBin_mul' (const 2) (intBin_natCast.comp x.snd')
  exact k.prod (intBin_mul' c (intBin_natCast.comp y.snd'))

theorem diagonal_poly : ComputableInPolyTime diagonal Vs N := by
  let n := snd N N
  exact binary_sum.comp (map (binary_mul' n n))

theorem weighted_rows_poly : ComputableInPolyTime weightedRows Vs Ws :=
  (map weightedRow_poly).comp (pairs_poly V)

theorem partitionEnergy_poly : ComputableInPolyTime partitionEnergy Ns E := by
  have origin := intBin_neg.comp (intBin_natCast.comp diagonal_poly)
  exact (origin.prod weighted_rows_poly).comp indexed_poly

theorem rankOne_npHard : NPHard E {e | Feasible e} :=
  Partition_npHard.trans ⟨partitionEnergy,partitionEnergy_poly,fun f => (partition_energy_iff f).symm⟩

theorem P_eq_NP_of_rankOne_solver (answer : Energy → Bool) (native : ComputableInPolyTime answer E B)
    (correct : ∀ xs, answer (partitionEnergy xs) = true ↔ Feasible (partitionEnergy xs))
    {α : Type} (encoding : α ↪ List Bool) : P encoding = NP encoding := by
  have part : Partition ∈ P Ns :=
    ⟨answer ∘ partitionEnergy,native.comp partitionEnergy_poly,fun xs =>
      ((correct xs).trans (partition_energy_iff xs)).symm⟩
  exact Partition_npComplete.P_eq_NP_of_mem_P part encoding

#print axioms fast_poly
#print axioms solve_poly
#print axioms partitionEnergy_poly
#print axioms rankOne_npHard
#print axioms P_eq_NP_of_rankOne_solver

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance
