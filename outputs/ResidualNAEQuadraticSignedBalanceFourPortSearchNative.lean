import ResidualNAEQuadraticSignedBalanceFourPortSearch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open BoundaryProjection.Closure (Pending Trial)
open Growth (Bounded initialWidth initialBits)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev F := encPair N (encPair N N)
private abbrev T := encPair N F
private abbrev Ts := encList T
private abbrev RS := encBalances
private abbrev R := encVertices
private abbrev O := encOption RS
private abbrev U := encOption O

theorem quadruples_poly : ComputableInPolyTime quadruples Ns Ts := by
  let ctx := fst (encPair Ns N) F
  let inner := mapWithInput (f:=fun (q : List Nat×Nat) p=>(q.2,p))
    (TripleProjection.Search.triples_poly.comp (fst Ns N)) (ctx.snd'.prod (snd (encPair Ns N) F))
  exact flatMapWithInput (f:=fun xs x=>(TripleProjection.Search.triples xs).map fun p=>(x,p)) id' inner

theorem candidates_poly : ComputableInPolyTime candidates RS Ts :=
  quadruples_poly.comp (CNF.computableInPolyTime_distinctVars N)

theorem eligible_poly : ComputableInPolyTime
    (fun q : Balances×Ports=>eligible q.1 q.2) (encPair RS T) B := by
  let key := snd RS T
  let split := BoundaryDiscover.split_poly.comp ((ports_poly.comp key).prod (fst RS T))
  exact bool_and' (valid_ports_poly.comp key) (binary_lt' (const 1) ((length_list_binary RS).comp split))

theorem trial_poly (k : Nat) : ComputableInPolyTime
    (fun q : Balances×Ports=>trial k q.1 q.2) (encPair RS T) U := by
  let bank := fst RS T
  let key := snd RS T
  let out := (Aggregate.rewrite_at_poly k).comp (key.prod bank)
  exact eligible_poly.ite (TripleProjection.Search.reduce_poly.comp (bank.prod out)) (const none)

attribute [local irreducible] trial in
theorem choose_poly (k : Nat) : ComputableInPolyTime
    (fun q : (Balances×Trial)×Ports=>choose k q.1.1 q.1.2 q.2) (encPair (encPair RS U) T) U := by
  let ctx := fst (encPair RS U) T
  let acc := ctx.snd'
  refine ((optionIsSome acc).ite acc ((trial_poly k).comp (ctx.fst'.prod (snd (encPair RS U) T)))).of_enc_eq ?_
  intro q
  cases q.1.2 <;> simp [choose,Function.comp_apply]

def horizonBits (rs : Balances) : Nat := initialBits rs+initialBits rs*Growth.delta

def bankCap (rs : Balances) : Nat :=
  (RS rs).length*(2*(initialWidth rs*(4*horizonBits rs+5))+1)

theorem bank_cap_poly : PolyBounded (fun rs : Balances=>(RS rs).length) bankCap := by
  have n : PolyBounded (fun rs : Balances=>(RS rs).length) (fun rs=>(RS rs).length) := .self
  have w := n.add (.const 5)
  have b := n.add (.const 1)
  have h := b.add (b.mul (.const Growth.delta))
  exact n.mul (((PolyBounded.const 2).mul (w.mul (((PolyBounded.const 4).mul h).add (.const 5)))).add (.const 1))

theorem horizon_ge_one (rs : Balances) : initialBits rs+Growth.delta≤horizonBits rs := by
  have h : 1≤ initialBits rs := by simp [initialBits]
  have h' := Nat.mul_le_mul_right Growth.delta h
  simp only [Nat.one_mul] at h'
  unfold horizonBits
  omega

theorem original_zero (rs : Balances) : (encNat 0).length≤ initialBits rs :=
  Growth.zero_bits.trans (by simp [initialBits])

theorem original_width (rs : Balances) : 5≤ initialWidth rs := by simp [initialWidth]

theorem trial_bits (k : Nat) (rs : Balances) (t : Ports) (tm : t∈candidates rs) :
    (U (trial k rs t)).length≤bankCap rs+2 := by
  cases h : trial k rs t with
  | none => simp [U]
  | some out =>
    cases out with
    | none => simp [U,O]
    | some q =>
      have len := (trial_some k rs t q h).1.le
      have safe := trial_bounded k rs t tm _ _ (Growth.initial_bounded rs)
        (original_width rs) (original_zero rs) q h
      have bound := Growth.bank_bits q (initialWidth rs) (horizonBits rs) (RS rs).length
        (Growth.weaken safe le_rfl (horizon_ge_one rs)) (len.trans (length_le_length_encList R rs))
      change (RS q).length≤bankCap rs at bound
      simp only [U,O,encOption_some,List.length_cons]
      omega

theorem plan_poly (k : Nat) : ComputableInPolyTime (plan k) RS U := by
  have growth := bank_cap_poly.add (PolyBounded.const 2)
  exact foldlWith_of_bounded_growth (step:=choose k) id' candidates_poly (const none) (choose_poly k)
    growth (fun rs acc t tm=>by
      cases acc with
      | none =>
        have bound := trial_bits k rs t tm
        simp only [choose,Option.orElse_none]
        omega
      | some out => simp [choose])

theorem joint_poly (k : Nat) : ComputableInPolyTime (jointPlan k) RS U := by
  refine (optionElimWithInput (body:=fun (_ : Balances) out=>some out)
    (TripleProjection.Search.Fixed.joint_poly k) (plan_poly k) ((optionSome O).comp (snd RS O))).of_enc_eq ?_
  intro rs
  cases h : TripleProjection.Search.Fixed.jointPlan k rs <;> simp [jointPlan,h]

#print axioms candidates_poly
#print axioms trial_poly
#print axioms bank_cap_poly
#print axioms plan_poly
#print axioms joint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search
