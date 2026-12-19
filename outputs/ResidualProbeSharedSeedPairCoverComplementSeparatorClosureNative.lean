import ResidualProbeSharedSeedPairCoverComplementSeparatorClosureCover

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated

open Function
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin encWeightedQuery)
open ComplementSeparator (Input Split input offer offer_poly cuts_poly tokens)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev Rs := encList Ns
private abbrev ORs := encOption Rs
private abbrev G := encPair Es Ns
private abbrev P := encPair Ns Rs
private abbrev S := encPair Rs Rs
private abbrev W := encWeightedQuery
private abbrev OB := encOption B
private abbrev Qs := encList W
private abbrev OQs := encOption Qs

set_option maxHeartbeats 1500000

theorem pick_poly (cap : Nat) : ComputableInPolyTime (fun p : Input => pick cap p.1 p.2) G (encOption P) :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := offer) ((cuts_poly cap).comp (snd Es Ns)) offer_poly

private theorem lift_parts_poly : ComputableInPolyTime (fun data : Split => data.2.map (data.1 ++ ·)) P Rs :=
  mapWithInput (f := fun (p : Split) part => p.1 ++ part) (snd Ns Rs)
    (listAppend' (fst P Ns).fst' (snd P Ns))

attribute [local irreducible] pick

theorem refine_poly (cap : Nat) : ComputableInPolyTime
    (fun p : Input => refinePart cap p.1 p.2) G ORs := by
  let length := (length_list N).comp (snd Es Ns)
  let worth := unary_lt' (const (encOut := U) cap) length
  let split := optionMapWithInput (f := fun (_ : Input) (p : Split) => p.2.map (p.1 ++ ·))
    (pick_poly cap) (lift_parts_poly.comp (snd G P))
  exact (worth.ite split (const none)).of_enc_eq (fun p => by
    by_cases big : cap < p.2.length <;> simp [refinePart,big])

attribute [local irreducible] refinePart

private theorem handle_poly (cap : Nat) : ComputableInPolyTime
    (fun p : (Edges × State) × List Nat =>
      match refinePart cap p.1.1 p.2 with
      | none => (p.1.2.1.tail,p.2::p.1.2.2)
      | some children => (children ++ p.1.2.1.tail,p.1.2.2)) (encPair (encPair Es S) Ns) S := by
  let X := encPair (encPair Es S) Ns
  let frame := fst (encPair Es S) Ns
  let headPart := snd (encPair Es S) Ns
  let tail := (listTail Ns).comp frame.snd'.fst'
  let done := frame.snd'.snd'
  let offer := (refine_poly cap).comp (frame.fst'.prod headPart)
  let move := tail.prod (cons' headPart done)
  let combine := (listAppend' (snd X Rs) (tail.comp (fst X Rs))).prod (done.comp (fst X Rs))
  exact (optionElimWithInput (body := fun (p : (Edges × State) × List Nat) newly =>
    (newly ++ p.1.2.1.tail,p.1.2.2)) offer move combine).of_enc_eq (fun p => by
      cases result : refinePart cap p.1.1 p.2 <;> simp [result])

theorem step_poly (cap : Nat) : ComputableInPolyTime (fun p : Edges × State => step cap p.1 p.2)
    (encPair Es S) S := by
  let X := encPair Es S
  let head := (ComputableInPolyTime.head? Ns).comp (snd Es S).fst'
  let dispatch := optionElimWithInput (body := fun (p : Edges × State) (names : List Nat) =>
    match refinePart cap p.1 names with
    | none => (p.2.1.tail,names::p.2.2)
    | some children => (children ++ p.2.1.tail,p.2.2)) head (snd Es S) (handle_poly cap)
  exact dispatch.of_enc_eq (fun ⟨h,pending,done⟩ => by
    cases pending with
    | nil => rfl
    | cons first tail => cases found : refinePart cap h first <;> simp [step,found])

private theorem initial_poly : ComputableInPolyTime initial G S :=
  (cons' ((AutarkyProfile.dedup_poly N).comp (snd Es Ns)) (const [])).prod (const [])

private theorem tokens_poly (cap : Nat) : ComputableInPolyTime (tokens cap) U U := by
  let small := unary_le' id' (const (encOut := U) cap)
  let above := unary_sub' (id' (encIn := U)) (const cap)
  let product := unary_mul' (const (encOut := U) (cap+3)) above
  let rank := unary_sub' product (const 1)
  exact (small.ite (const 1) rank).of_enc_eq (fun n => by
    by_cases low : n ≤ cap <;> simp [tokens,low])

theorem fuel_poly (cap : Nat) : ComputableInPolyTime (fuel cap) G U :=
  (tokens_poly cap).comp ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp (snd Es Ns)))

private def rowCap (base : Input) : Nat := (G base).length*(2*(G base).length+1)

private def sizeCap (cap : Nat) (base : Input) : Nat :=
  3*(fuel cap base*(2*rowCap base+1))+1

private theorem known_row_size {base : Input} {part : List Nat}
    (unique : part.Nodup) (subset : part ⊆ base.2) : (Ns part).length ≤ rowCap base := by
  have nameTape : (Ns base.2).length ≤ (G base).length := by
    change (Ns base.2).length ≤ (encPair Es Ns base).length
    rw [length_encPair]
    omega
  have partLength : part.length ≤ (G base).length := by
    rw [← List.toFinset_card_of_nodup unique]
    have keySubset : part.toFinset ⊆ base.2.toFinset :=
      fun _ hx => List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hx))
    exact (Finset.card_le_card keySubset).trans ((List.toFinset_card_le _).trans
      ((length_le_length_encList N base.2).trans nameTape))
  have row := length_encList_le N part (fun x hx =>
    (length_le_encList_of_mem N (subset hx)).trans nameTape)
  exact row.trans (Nat.mul_le_mul_right _ partLength)

private theorem state_size {cap : Nat} {base : Input} {s : State} (keys : withinKeys base s)
    (count : rank cap s.1 + s.2.length ≤ fuel cap base) : (S s).length ≤ sizeCap cap base := by
  have lengthPending : s.1.length ≤ fuel cap base := (length_le_rank cap s.1).trans (by omega)
  have lengthDone : s.2.length ≤ fuel cap base := by omega
  have each (part : List Nat) (member : part ∈ s.1 ++ s.2) : (Ns part).length ≤ rowCap base :=
    let shape := keys part member
    known_row_size shape.1 shape.2
  have pendingTape : (Rs s.1).length ≤ fuel cap base*(2*rowCap base+1) :=
    (length_encList_le Ns s.1 (fun x hx => each x (List.mem_append_left _ hx))).trans
      (Nat.mul_le_mul_right _ lengthPending)
  have doneTape : (Rs s.2).length ≤ fuel cap base*(2*rowCap base+1) :=
    (length_encList_le Ns s.2 (fun x hx => each x (List.mem_append_right _ hx))).trans
      (Nat.mul_le_mul_right _ lengthDone)
  change (encPair Rs Rs s).length ≤ sizeCap cap base
  rw [length_encPair]
  unfold sizeCap
  omega

attribute [local irreducible] initial fuel step

theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) G S := by
  have len : PolyBounded (fun base : Input => (G base).length) (fun base => (G base).length) := .self
  have row : PolyBounded (fun base : Input => (G base).length) rowCap :=
    len.mul (((PolyBounded.const 2).mul len).add (.const 1))
  have capacity : PolyBounded (fun base : Input => (G base).length) (sizeCap cap) :=
    (((PolyBounded.const 3).mul ((fuel_poly cap).polyBounded.mul
      (((PolyBounded.const 2).mul row).add (.const 1)))).add (.const 1))
  exact (iterateWith_spec (fst Es Ns) (fuel_poly cap) initial_poly (step_poly cap)
    (fun base _ s => withinKeys base s ∧ rank cap s.1 + s.2.length ≤ fuel cap base)
    (fun base => ⟨initial_keys base,(iterate_bounds cap base 0).2.1⟩)
    (fun _ _ _ _ h => ⟨step_keys h.1,(step_capacity h.1).trans h.2⟩)
    capacity (fun _ _ _ _ h => state_size h.1 h.2)).1

attribute [local irreducible] run ComplementJoin.totalCost input

theorem plan_poly (cap : Nat) : ComputableInPolyTime (plan cap) W OQs := by
  let graph := (fst (encPair Es Es) N).fst'
  let base := ComplementSeparator.input_poly.comp graph
  let done := (run_poly cap).snd'.comp base
  let money := (id' (encIn := W)).prod ComplementJoin.total_cost_poly
  exact (ComplementJoin.plan_with_poly.comp (money.prod done)).of_enc_eq (fun _ => rfl)

def solve (cap : Nat) (q : WeightedQuery) : Option Bool := (plan cap q).bind ComplementJoin.finish

theorem solve_exact {cap : Nat} {q : WeightedQuery} {b : Bool} (answer : solve cap q = some b) :
    b = true ↔ weightedWithin q := by
  cases found : plan cap q with
  | none => simp [solve,found] at answer
  | some ps =>
    have decision : ComplementJoin.finish ps = some b := by simpa [solve,found] using answer
    exact (ComplementJoin.finish_exact decision).trans (plan_exact found)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) W OB :=
  (optionElimWithInput (body := fun (_ : WeightedQuery) qs => ComplementJoin.finish qs)
    (plan_poly cap) (const none) (ComplementJoin.finish_poly.comp (snd W Qs))).of_enc_eq
    (fun q => by cases found : plan cap q <;> simp [solve,found])

def portfolio (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (solve cap q).orElse (fun _ => ComplementSeparator.portfolio cap width q)

theorem portfolio_exact {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (answer : portfolio cap width q = some b) : b = true ↔ weightedWithin q := by
  cases found : solve cap q with
  | none => exact ComplementSeparator.portfolio_exact (by simpa [portfolio,found] using answer)
  | some value =>
    have same : value = b := by simpa [portfolio,found] using answer
    exact same ▸ solve_exact found

theorem portfolio_preserves {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (prior : ComplementSeparator.portfolio cap width q = some b) : portfolio cap width q = some b := by
  cases found : solve cap q with
  | none => simp [portfolio,found,prior]
  | some value =>
    have same : value = b := Bool.eq_iff_iff.mpr
      ((solve_exact found).trans (ComplementSeparator.portfolio_exact prior).symm)
    simp [portfolio,found,same]

theorem portfolio_poly (cap width : Nat) : ComputableInPolyTime (portfolio cap width) W OB := by
  have together := optionElimWithInput (body := fun (_ : WeightedQuery) b => some b) (solve_poly cap)
    (ComplementSeparator.portfolio_poly cap width) ((optionSome B).comp (snd W B))
  exact together.of_enc_eq (fun q => by cases found : solve cap q <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator.Repeated
