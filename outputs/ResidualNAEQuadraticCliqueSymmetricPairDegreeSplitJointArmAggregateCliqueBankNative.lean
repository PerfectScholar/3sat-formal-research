import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateCliqueBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations equations_poly)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ns := encList N
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev F := encPair Ns I
private abbrev Fs := encList F
private abbrev Ps := encList (encPair K B)
private abbrev O := encOption B

theorem clique_bank_rows_poly : ComputableInPolyTime cliqueBankRows Fs Ws := by
  have emit : ComputableInPolyTime (fun p : CliqueBank×CliqueFactor=>uniform p.2.1 p.2.2)
      (encPair Fs F) Ws := uniform_poly.comp (snd Fs F)
  exact flatMapWithInput (f:=fun (_ : CliqueBank) b=>uniform b.1 b.2) (id' (encIn:=Fs)) emit

theorem clique_factor_floor_poly : ComputableInPolyTime cliqueFactorFloor F I := by
  let half := unary_div' ((length_list N).comp (fst Ns I)) (const 2)
  let count := intBin_natCast.comp (unary_to_binary.comp half)
  exact intBin_neg.comp (intBin_mul' (snd Ns I) count)

theorem clique_bank_floor_poly : ComputableInPolyTime cliqueBankFloor Fs I :=
  intBin_sum.comp (map clique_factor_floor_poly)

private theorem clique_dedup_names_poly : ComputableInPolyTime (fun xs : List Nat=>xs.eraseDups) Ns Ns :=
  eraseDupsByWithInput (r:=fun (_ : List Nat) (x y : Nat)=>x==y)
    id' (beq (fst (encPair Ns N) N).snd' (snd (encPair Ns N) N))

theorem clique_bank_valid_poly : ComputableInPolyTime cliqueBankValid Fs B := by
  let factor := snd Fs F
  let positive := intBin_le' (const 0) factor.snd'
  let unique := beq (clique_dedup_names_poly.comp factor.fst') factor.fst'
  exact allWithInput (test:=fun (_ : CliqueBank) b=>decide (0≤b.2) && (b.1.eraseDups==b.1))
    id' (bool_and' positive unique)

theorem clique_pair_keys_poly : ComputableInPolyTime cliquePairKeys Ns (encList K) := by
  let xs := fst Ns U
  let i := unary_mul' (const 2) (snd Ns U)
  let first := listGetDWithInput xs i 0
  let second := listGetDWithInput xs (unary_add' i (const 1)) 0
  let amount := unary_range' (unary_div' (length_list N) (const 2))
  exact mapWithInput (f:=fun (xs : List Nat) i=>(xs.getD (2*i) 0,xs.getD (2*i+1) 0))
    amount (first.prod second)

attribute [local irreducible] cliquePairKeys

theorem clique_bank_pins_poly : ComputableInPolyTime cliqueBankPins Fs Ps := by
  let pairs := clique_pair_keys_poly.comp (fst Ns I)
  let mark := (snd F K).prod (const (encOut:=B) true)
  let pins := mapWithInput (f:=fun (_ : CliqueFactor) p=>(p,true)) pairs mark
  have emit : ComputableInPolyTime (fun p : CliqueBank×CliqueFactor=>
      (cliquePairKeys p.2.1).map fun q=>(q,true)) (encPair Fs F) Ps := pins.comp (snd Fs F)
  exact flatMapWithInput (f:=fun (_ : CliqueBank) b=>(cliquePairKeys b.1).map fun p=>(p,true))
    (id' (encIn:=Fs)) emit

attribute [local irreducible] cliqueBankValid cliqueBankPins cliqueBankFloor

theorem clique_bank_decision_poly :
    ComputableInPolyTime (fun p : CliqueBank×Int=>cliqueBankDecision p.1 p.2) (encPair Fs I) O := by
  let bs := fst Fs I
  let t := snd Fs I
  let valid := clique_bank_valid_poly.comp bs
  let below := intBin_lt' t (clique_bank_floor_poly.comp bs)
  let compatible := XORSAT.computableInPolyTime_solve.comp (equations_poly.comp (clique_bank_pins_poly.comp bs))
  let go := below.ite_decide (const (encOut:=O) (some false))
    (compatible.ite (const (some true)) (const none))
  refine (valid.ite go (const none)).of_enc_eq ?_
  intro p
  cases h : cliqueBankValid p.1 <;> simp [cliqueBankDecision,h,Function.comp_apply]

theorem clique_factor_candidate_poly :
    ComputableInPolyTime (fun p : List Coupling×Coupling=>cliqueFactorCandidate p.1 p.2) (encPair Ws W) F := by
  let X := encPair Ws W
  let env := fst X N
  let es := env.fst'
  let r := env.snd'
  let x := snd X N
  let u := r.fst'.fst'
  let v := r.fst'.snd'
  let wu := TwoClasses.lookup_poly.comp (es.prod (u.prod x))
  let wv := TwoClasses.lookup_poly.comp (es.prod (v.prod x))
  let keep := bool_or' (bool_or' (beq x u) (beq x v))
    (bool_and' (beq wu r.snd') (beq wv r.snd'))
  let names := filterWithInput (test:=fun (p : List Coupling×Coupling) x=>x==p.2.1.1 || x==p.2.1.2 ||
    (TwoClasses.lookupWeight p.1 p.2.1.1 x==p.2.2 && TwoClasses.lookupWeight p.1 p.2.1.2 x==p.2.2))
    (live_poly.comp (fst Ws W)) keep
  exact names.prod (snd Ws W).snd'

attribute [local irreducible] cliqueFactorCandidate

theorem discover_clique_bank_poly : ComputableInPolyTime discoverCliqueBank Ws Fs := by
  let proposed := mapWithInput (f:=fun (es : List Coupling) r=>cliqueFactorCandidate es r) id'
    clique_factor_candidate_poly
  exact eraseDupsByWithInput (r:=fun (_ : List Coupling) (x y : CliqueFactor)=>x==y)
    proposed (beq (fst (encPair Ws F) F).snd' (snd (encPair Ws F) F))

attribute [local irreducible] discoverCliqueBank cliqueBankRows

theorem clique_energy_equal_poly :
    ComputableInPolyTime (fun p : Energy×Energy=>cliqueEnergyEqual p.1 p.2) (encPair E E) B := by
  let X := encPair E E
  let e := fst E E
  let r := snd E E
  let a := allWithInput (test:=fun (p : Energy×Energy) row=>p.2.2.contains row)
    e.snd' (contains (fst X W).snd'.snd' (snd X W))
  let b := allWithInput (test:=fun (p : Energy×Energy) row=>p.1.2.contains row)
    r.snd' (contains (fst X W).fst'.snd' (snd X W))
  exact bool_and' (bool_and' (beq e.fst' r.fst') a) b

theorem clique_bank_check_poly :
    ComputableInPolyTime (fun p : Energy×CliqueBank=>cliqueBankCheck p.1 p.2) (encPair E Fs) B := by
  let e := fst E Fs
  let template := e.fst'.prod (clique_bank_rows_poly.comp (snd E Fs))
  exact clique_energy_equal_poly.comp ((Recover.normalize_poly.comp template).prod (Recover.normalize_poly.comp e))

attribute [local irreducible] cliqueBankCheck cliqueBankDecision

theorem aggregate_clique_decide_poly : ComputableInPolyTime aggregateCliqueDecide E O := by
  let e := fst E Fs
  let bs := snd E Fs
  let result := clique_bank_decision_poly.comp (bs.prod e.fst')
  let body := clique_bank_check_poly.ite result (const none)
  exact (body.comp (id'.prod (discover_clique_bank_poly.comp (snd I Ws)))).comp Recover.normalize_poly

#print axioms clique_pair_keys_poly
#print axioms clique_bank_decision_poly
#print axioms discover_clique_bank_poly
#print axioms aggregate_clique_decide_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

