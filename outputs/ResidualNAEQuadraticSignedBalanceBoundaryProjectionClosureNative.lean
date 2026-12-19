import ResidualNAEQuadraticSignedBalanceBoundaryProjectionClosure
import ResidualNAEQuadraticSignedBalanceBoundaryProjectionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open Feedback (State Models)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev K := encKey
private abbrev P := encList RS
private abbrev J := encPair RS K
private abbrev X := encPair J P
private abbrev O := encOption RS
private abbrev T := encOption O
private abbrev M := encPair B O
private abbrev S := Feedback.encState
private abbrev OB := encOption B

attribute [local irreducible] BoundaryProjection.rewritten in
theorem assembled_poly (k : Nat) : ComputableInPolyTime
    (fun q : (Balances×Key)×List Balances=>assembled k q.1.1 q.1.2 q.2) X T := by
  let ctx := fst J P
  let ps := snd J P
  let rewritten := (BoundaryProjection.rewritten_poly k).comp (ctx.snd'.prod ps)
  let flat := optionMapWithInput (f:=fun (_ : (Balances×Key)×List Balances) z=>z.flatten)
    rewritten (BoundaryProjection.flatten_poly.comp (snd X P))
  let dst := snd X RS
  let next := (AutarkyProfile.dedup_poly R).comp dst
  let old := (fst X RS).fst'.fst'
  let good := binary_lt' ((length_list_binary R).comp next) ((length_list_binary R).comp old)
  let accepted := (optionSome O).comp ((optionSome RS).comp next)
  have body : ComputableInPolyTime (fun q : ((Balances×Key)×List Balances)×Balances=>
      if q.2.dedup.length<q.1.1.1.length then some (some q.2.dedup) else none) (encPair X RS) T := by
    refine (good.ite accepted (const (encOut:=T) none)).of_enc_eq ?_
    intro q
    by_cases h : q.2.dedup.length<q.1.1.1.length <;> simp [h,Function.comp_apply]
  let eligible := binary_lt' (const 1) ((length_list_binary RS).comp ps)
  let inner := optionElimWithInput (body:=fun (q : (Balances×Key)×List Balances) z=>
    if z.dedup.length<q.1.1.length then some (some z.dedup) else none)
    flat (const (encOut:=T) (some none)) body
  refine (eligible.ite inner (const none)).of_enc_eq ?_
  intro q
  by_cases h : 1<q.2.length
  · cases hr : BoundaryProjection.rewritten k q.1.2 q.2 <;> simp [assembled,h,hr,Function.comp_apply]
  · simp [assembled,h,Function.comp_apply]

attribute [local irreducible] assembled in
theorem trial_poly (k : Nat) : ComputableInPolyTime (fun q : Balances×Key=>trial k q.1 q.2) J T := by
  let key := snd RS K
  let ports := cons' key.fst' (cons' key.snd' (const (encOut:=encList N) []))
  let split := BoundaryDiscover.split_poly.comp (ports.prod (fst RS K))
  exact (beq key.fst' key.snd').ite (const none) ((assembled_poly k).comp (id'.prod split))

attribute [local irreducible] trial in
theorem choose_poly (k : Nat) : ComputableInPolyTime
    (fun q : (Balances×Trial)×Key=>choose k q.1.1 q.1.2 q.2) (encPair (encPair RS T) K) T := by
  let ctx := fst (encPair RS T) K
  let acc := ctx.snd'
  refine ((optionIsSome acc).ite acc ((trial_poly k).comp (ctx.fst'.prod (snd (encPair RS T) K)))).of_enc_eq ?_
  intro q
  cases q.1.2 <;> simp [choose,Function.comp_apply]

theorem row_bits (rs : Balances) {r : Vertices} (rm : r∈rs) : (R r).length≤(RS rs).length :=
  (List.single_le_sum (fun n _=>Nat.zero_le n) _ (List.mem_map_of_mem (f:=fun r=>(R r).length) rm)).trans
    (sum_length_le_length_encList R rs)

theorem name_bits (rs : Balances) (x : Nat) (xm : x∈BoundaryAgreement.support rs) :
    (N x).length≤(RS rs).length := by
  obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp xm
  obtain ⟨l,lm,rfl⟩ := List.mem_map.mp xr
  have a := length_le_encPair_left N B l
  have b := (List.single_le_sum (fun n _=>Nat.zero_le n) _ (List.mem_map_of_mem (f:=fun l=>(L l).length) lm)).trans
    (sum_length_le_length_encList L r)
  exact a.trans (b.trans (row_bits rs rm))

theorem pin_bits (rs : Balances) (p : Key) (b : Bool)
    (pm : p.1∈BoundaryAgreement.support rs) (qm : p.2∈BoundaryAgreement.support rs) :
    (R (ModFour.pinRow (p,b))).length≤8*(RS rs).length+10 := by
  have h1 := name_bits rs p.1 pm
  have h2 := name_bits rs p.2 qm
  have eq : (R (ModFour.pinRow (p,b))).length=4*(N p.1).length+4*(N p.2).length+10 := by
    simp only [ModFour.pinRow,length_encList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,length_encPair,
      encBool_apply,List.length_singleton]
    change 2*(2*(N p.1).length+1+1)+1+(2*(2*(N p.2).length+1+1)+1+0)=_
    omega
  rw [eq]
  omega

def bankCap (rs : Balances) : Nat := (RS rs).length*(16*(RS rs).length+21)

theorem bank_cap_poly : PolyBounded (fun rs : Balances=>(RS rs).length) bankCap :=
  PolyBounded.self.mul (((PolyBounded.const 16).mul .self).add (.const 21))

theorem bank_bits (orig rs : Balances) (len : rs.length≤orig.length)
    (safe : ∀ r∈rs,RowSafe orig r) : (RS rs).length≤bankCap orig := by
  have each (r : Vertices) (rm : r∈rs) : (R r).length≤8*(RS orig).length+10 := by
    rcases safe r rm with existing|⟨p,b,pm,qm,rfl⟩
    · have h := row_bits orig existing
      omega
    · exact pin_bits orig p b pm qm
  rw [length_encList]
  calc
    _≤(rs.map (fun _=>16*(RS orig).length+21)).sum := by
      apply List.sum_le_sum
      intro r rm
      have h := each r rm
      change 2*(R r).length+1≤16*(RS orig).length+21
      omega
    _=rs.length*(16*(RS orig).length+21) := by simp [List.map_const',List.sum_replicate]
    _≤bankCap orig := Nat.mul_le_mul_right _ (len.trans (length_le_length_encList R orig))

theorem trial_bits (k : Nat) (rs : Balances) (p : Key) (pm : p∈BoundarySearch.candidates rs) :
    (T (trial k rs p)).length≤bankCap rs+2 := by
  cases h : trial k rs p with
  | none => simp [T]
  | some out =>
    cases out with
    | none => simp [T,O]
    | some q =>
      have len := (trial_some k rs p q h).1.le
      have safe := trial_safe k rs rs p pm (fun r rm=>Or.inl rm) q h
      have bound := bank_bits rs q len safe
      simp only [T,O,encOption_some,List.length_cons]
      omega

theorem plan_poly (k : Nat) : ComputableInPolyTime (plan k) RS T := by
  have growth := bank_cap_poly.add (PolyBounded.const 2)
  exact foldlWith_of_bounded_growth (step:=choose k) id' BoundarySearch.candidates_poly (const none) (choose_poly k)
    growth (fun rs acc p pm=>by
      cases acc with
      | none =>
        have bound := trial_bits k rs p pm
        simp only [choose,Option.orElse_none]
        omega
      | some out => simp [choose])

attribute [local irreducible] plan in
theorem advance_some_poly (k : Nat) : ComputableInPolyTime (fun rs=>advance k (some rs)) RS O :=
  optionGetDWithInput (plan_poly k) ((optionSome RS).comp id')

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) O O := by
  refine (optionElimWithInput (body:=fun (_ : Pending) rs=>advance k (some rs))
    id' (const (encOut:=O) none) ((advance_some_poly k).comp (snd O RS))).of_enc_eq ?_
  intro p
  cases p <;> rfl

attribute [local irreducible] advance in
theorem fast_tick_poly (k : Nat) : ComputableInPolyTime (fastTick k) M M := by
  let src := snd B O
  let next := (advance_poly k).comp src
  exact (fst B O).ite id' ((beq next src).prod next)

def cap (rs : Balances) : Nat := bankCap rs+4

theorem cap_poly : PolyBounded (fun rs : Balances=>(RS rs).length) cap :=
  bank_cap_poly.add (.const 4)

theorem cap_reachable (k : Nat) (rs : Balances) (n : Nat) :
    (M ((fastTick k)^[n] (false,some rs))).length≤cap rs := by
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  rw [(fast_iterate k rs n).1]
  cases h : (advance k)^[n] (some rs) with
  | none => simp [O,cap]
  | some out =>
    obtain ⟨len,safe⟩ := reachable k rs n out h
    have bound := bank_bits rs out len safe
    simp only [O,encOption_some,List.length_cons,cap]
    omega

theorem fast_close_poly (k : Nat) : ComputableInPolyTime (fastClose k) RS O := by
  let count := unary_add' (length_list R) (const 1)
  let init := (const (encIn:=RS) (encOut:=B) false).prod ((optionSome RS).comp id')
  have loop := iterateWith (step:=fun (_ : Balances) s=>fastTick k s) (id' (encIn:=RS)) count init
    ((fast_tick_poly k).comp (snd RS M)) cap_poly (fun rs i _=>cap_reachable k rs i)
  exact loop.snd'

def decidePending (k : Nat) (s : Pending) : Option Bool :=
  match s with
  | none => some false
  | some rs =>
    (Articulation.Closure.solve k ([],rs)).orElse fun _=>BoundarySearch.solveRows k rs

theorem decide_pending_exact (k : Nat) (s : Pending) (b : Bool) (hit : decidePending k s=some b) :
    b=true↔OptionSat s := by
  cases s with
  | none =>
    have eq : b=false := by simpa [decidePending] using hit.symm
    simp [eq,OptionSat]
  | some rs =>
    cases h : Articulation.Closure.solve k ([],rs) with
    | none => exact BoundarySearch.solve_rows_exact k rs b (by simpa [decidePending,h] using hit)
    | some out =>
      have yes : Articulation.Closure.solve k ([],rs)=some b := by simpa [decidePending,h] using hit
      exact (Articulation.Closure.solve_exact k _ b yes).trans (exists_congr (ReducedReach.empty_pins rs))

def solve (k : Nat) (s : State) : Option Bool :=
  decidePending k (fastClose k (Components.prepare (Gram.rows s)))

theorem solve_exact (k : Nat) (s : State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Models s a :=
  (decide_pending_exact k _ b hit).trans ((fast_close_exact k _).trans (exists_congr (fun a=>
    (Components.prepare_exact (Gram.rows s) a).trans (Gram.models_rows s a))))

theorem decide_pending_poly (k : Nat) : ComputableInPolyTime (decidePending k) O OB := by
  let pure := (Articulation.Closure.solve_poly k).comp ((const (encOut:=encPins) []).prod (id' (encIn:=RS)))
  let run := CliqueBalance.Recover.FourBoundary.or_else_poly pure (BoundarySearch.solve_rows_poly k)
  refine (optionElimWithInput (body:=fun (_ : Pending) rs=>
    (Articulation.Closure.solve k ([],rs)).orElse fun _=>BoundarySearch.solveRows k rs) id'
    (const (encOut:=OB) (some false)) (run.comp (snd O RS))).of_enc_eq ?_
  intro s
  cases s <;> rfl

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S OB :=
  (decide_pending_poly k).comp ((fast_close_poly k).comp (Components.prepare_poly.comp Gram.rows_poly))

#print axioms plan_poly
#print axioms cap_reachable
#print axioms fast_close_poly
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Closure
