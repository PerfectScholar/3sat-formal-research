import ResidualSignedChoiceHallOccurrenceBarrier
import PvsNPNativeBridge
import CslibFrontier.Logics.Propositional.CNF.PolyTime

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev NS := encList N
private abbrev Out := encSignQuery

variable {V : Type} [DecidableEq V] (enc : V ↪ List Bool)

theorem rowSlots_poly : ComputableInPolyTime (fun p : CNF V × Literal V => rowSlots p.1 p.2)
    (encPair (encCNFOver enc) (encPair enc B)) NS := by
  let C := encCNFOver enc
  let R := encClause enc
  let L := encPair enc B
  let J := encPair R U
  let args := encPair C L
  let step := encPair args J
  have indexed := (zipIdx R).comp (fst C L)
  have selected := filterWithInput (test := fun (p : CNF V × Literal V) cell => cell.1.contains p.2)
    indexed (contains (snd args J).fst' (fst args J).snd')
  exact (map (unary_to_binary.comp (snd R U))).comp selected

theorem query_poly : ComputableInPolyTime (query (V := V)) (encCNFOver enc) Out := by
  let C := encCNFOver enc
  let ctx := encPair C enc
  let v := snd C enc
  let f := fst C enc
  have pending := (map unary_to_binary).comp (unary_range' (length_list (encClause enc)))
  have low := (rowSlots_poly enc).comp (f.prod (v.prod (const (encOut := B) false)))
  have high := (rowSlots_poly enc).comp (f.prod (v.prod (const (encOut := B) true)))
  have menus := mapWithInput (f := fun (f : CNF V) v => (rowSlots f (v,false),rowSlots f (v,true)))
    (CNF.computableInPolyTime_distinctVars enc) (low.prod high)
  have nameRange : ComputableInPolyTime (fun f : CNF V => List.range f.length) C NS :=
    pending.of_enc_eq (fun _ => by simp)
  exact nameRange.prod (nameRange.prod menus)

def fromThreeSAT (f : CNF Nat) : SignQuery := query f.toThreeOccurrence

theorem fromThreeSAT_poly : ComputableInPolyTime fromThreeSAT encCNF Out :=
  (query_poly (encPair N (encPair U U))).comp (CNF.computableInPolyTime_toThreeOccurrence N)

def TwoSlots (q : SignQuery) : Prop := ∀ i b,(PairSaturation.options q i b).card ≤ 2

theorem fromThreeSAT_twoSlots (f : CNF Nat) : TwoSlots (fromThreeSAT f) := reduction_menu_bound f

theorem fromThreeSAT_exact (f : CNF Nat) :
    Feasible (fromThreeSAT f).2.1.toFinset (PairSaturation.options (fromThreeSAT f)) ↔ f.Satisfiable :=
  reduction_exact f

private def widthThree (f : CNF Nat) : Bool := f.all (fun c => decide (c.length ≤ 3))

private theorem widthThree_poly : ComputableInPolyTime widthThree encCNF B := by
  let R := encClause N
  exact allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3)) id'
    (unary_le' ((length_list (encPair N B)).comp (snd encCNF R)) (const 3))

theorem P_eq_NP_of_twoSlot_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask Out B)
    (correct : ∀ q, TwoSlots q → (ask q = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q)))
    {Input : Type} (inEncoding : Input ↪ List Bool) : P inEncoding = NP inEncoding := by
  let solve (f : CNF Nat) := if widthThree f then ask (fromThreeSAT f) else false
  have program : ComputableInPolyTime solve encCNF B := widthThree_poly.ite (runtime.comp fromThreeSAT_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve program _ inEncoding
  intro f
  have checked : widthThree f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by simp [widthThree,List.all_eq_true]
  change solve f = true ↔ (∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable
  rw [← checked]
  by_cases yes : widthThree f = true
  · simpa [solve,yes] using (correct _ (fromThreeSAT_twoSlots f)).trans (fromThreeSAT_exact f)
  · simp [solve,yes]

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
