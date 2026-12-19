import ResidualNAEQuadraticSignedBalanceTripleProjectionSearch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open TripleTable (Ports)
open BoundaryProjection.Closure (Pending Trial)
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev K := encKey
private abbrev T := encPair N K
private abbrev Ts := encList T
private abbrev O := encOption RS
private abbrev U := encOption O

theorem triples_poly : ComputableInPolyTime triples Ns Ts := by
  let ctx := fst (encPair Ns N) K
  let inner := mapWithInput (f:=fun (q : List Nat×Nat) p=>(q.2,p))
    ((CliqueBalance.pairs_poly N).comp (fst Ns N)) (ctx.snd'.prod (snd (encPair Ns N) K))
  exact flatMapWithInput (f:=fun xs x=>(CliqueBalance.pairs xs).map fun p=>(x,p)) id' inner

theorem candidates_poly : ComputableInPolyTime candidates RS Ts :=
  triples_poly.comp (CNF.computableInPolyTime_distinctVars N)

theorem reduce_poly : ComputableInPolyTime
    (fun q : Balances×Pending=>reduce q.1 q.2) (encPair RS O) U := by
  let old := (fst (encPair RS O) RS).fst'
  let next := (AutarkyProfile.dedup_poly R).comp (snd (encPair RS O) RS)
  let good := binary_lt' ((length_list_binary R).comp next) ((length_list_binary R).comp old)
  let accepted := (optionSome O).comp ((optionSome RS).comp next)
  have body : ComputableInPolyTime (fun q : (Balances×Pending)×Balances=>
    if q.2.dedup.length<q.1.1.length then some (some q.2.dedup) else none) (encPair (encPair RS O) RS) U := by
    refine (good.ite accepted (const (encOut:=U) none)).of_enc_eq ?_
    intro q
    by_cases h : q.2.dedup.length<q.1.1.length <;> simp [h,Function.comp_apply]
  refine (optionElimWithInput (body:=fun (q : Balances×Pending) z=>
    if z.dedup.length<q.1.length then some (some z.dedup) else none)
    (snd RS O) (const (encOut:=U) (some none)) body).of_enc_eq ?_
  intro q
  cases q.2 <;> rfl

theorem eligible_poly : ComputableInPolyTime
    (fun q : Balances×Ports=>eligible q.1 q.2) (encPair RS T) B := by
  let key := snd RS T
  let split := BoundaryDiscover.split_poly.comp ((ports_poly.comp key).prod (fst RS T))
  exact bool_and' (valid_ports_poly.comp key) (binary_lt' (const 1) ((length_list_binary RS).comp split))

attribute [local irreducible] eligible reduce rewriteAt in
theorem trial_poly (k : Nat) : ComputableInPolyTime
    (fun q : Balances×Ports=>trial k q.1 q.2) (encPair RS T) U := by
  let bank := fst RS T
  let key := snd RS T
  let out := (rewrite_at_poly k).comp (key.prod bank)
  exact eligible_poly.ite (reduce_poly.comp (bank.prod out)) (const none)

attribute [local irreducible] trial in
theorem choose_poly (k : Nat) : ComputableInPolyTime
    (fun q : (Balances×Trial)×Ports=>choose k q.1.1 q.1.2 q.2) (encPair (encPair RS U) T) U := by
  let ctx := fst (encPair RS U) T
  let acc := ctx.snd'
  refine ((optionIsSome acc).ite acc ((trial_poly k).comp (ctx.fst'.prod (snd (encPair RS U) T)))).of_enc_eq ?_
  intro q
  cases q.1.2 <;> simp [choose,Function.comp_apply]

theorem fresh_bits (orig : Balances) (r : Vertices) (len : r.length≤3)
    (names : ∀ l∈r,l.1∈BoundaryAgreement.support orig) :
    (R r).length≤12*(RS orig).length+15 := by
  rw [length_encList]
  calc
    _≤(r.map (fun _=>4*(RS orig).length+5)).sum := by
      apply List.sum_le_sum
      intro l lm
      have h := BoundaryProjection.Closure.name_bits orig l.1 (names l lm)
      change (N l.1).length≤(RS orig).length at h
      simp only [length_encPair,encBool_apply,List.length_singleton]
      change 2*(2*(N l.1).length+1+1)+1≤4*(RS orig).length+5
      omega
    _=r.length*(4*(RS orig).length+5) := by simp [List.map_const',List.sum_replicate]
    _≤12*(RS orig).length+15 := by
      have h := Nat.mul_le_mul_right (4*(RS orig).length+5) len
      omega

def bankCap (rs : Balances) : Nat := (RS rs).length*(24*(RS rs).length+31)

theorem bank_cap_poly : PolyBounded (fun rs : Balances=>(RS rs).length) bankCap :=
  PolyBounded.self.mul (((PolyBounded.const 24).mul .self).add (.const 31))

theorem bank_bits (orig rs : Balances) (len : rs.length≤orig.length)
    (safe : ∀ r∈rs,RowSafe orig r) : (RS rs).length≤bankCap orig := by
  have each (r : Vertices) (rm : r∈rs) : (R r).length≤12*(RS orig).length+15 := by
    rcases safe r rm with old|⟨sz,names⟩
    · have h := BoundaryProjection.Closure.row_bits orig old
      change (R r).length≤(RS orig).length at h
      omega
    · exact fresh_bits orig r sz names
  rw [length_encList]
  calc
    _≤(rs.map (fun _=>24*(RS orig).length+31)).sum := by
      apply List.sum_le_sum
      intro r rm
      have h := each r rm
      change 2*(R r).length+1≤24*(RS orig).length+31
      omega
    _=rs.length*(24*(RS orig).length+31) := by simp [List.map_const',List.sum_replicate]
    _≤bankCap orig := Nat.mul_le_mul_right _ (len.trans (length_le_length_encList R orig))

theorem trial_bits (k : Nat) (rs : Balances) (t : Ports) (tm : t∈candidates rs) :
    (U (trial k rs t)).length≤bankCap rs+2 := by
  cases h : trial k rs t with
  | none => simp [U]
  | some out =>
    cases out with
    | none => simp [U,O]
    | some q =>
      have len := (trial_some k rs t q h).1.le
      have safe := trial_safe k rs rs t tm (fun r rm=>Or.inl rm) q h
      have bound := bank_bits rs q len safe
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

#print axioms candidates_poly
#print axioms trial_poly
#print axioms bank_bits
#print axioms plan_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search
