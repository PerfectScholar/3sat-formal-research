import ResidualAffineObservationRankPrivateGroupReadingsSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn)
open AffineClauseVolume (Query Satisfiable)
open PrivateGroupProjection (Problem obstruction)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2800000
set_option maxRecDepth 17500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev Bt := encList K
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev P := encPair G (encList G)
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev V := encOption B

attribute [local irreducible] AffineRelativeBasis.select XORSAT.solve in
theorem reduced_poly : ComputableInPolyTime reduced P (encList G) := by
  let ctx := fst P G
  let piece := snd P G
  let sat := XORSAT.computableInPolyTime_solve.comp (listAppend' piece ctx.fst')
  let good := filterWithInput (test := fun (p : Problem) O => XORSAT.solve (O ++ p.1))
    (snd G (encList G)) sat
  let compact := AffineRelativeBasis.select_poly.comp (ctx.fst'.prod piece)
  exact mapWithInput (f := fun (p : Problem) O => AffineRelativeBasis.select p.1 O) good compact

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop
private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop

theorem bank_poly : ComputableInPolyTime bank (encList G) Bt :=
  (AutarkyProfile.dedup_poly K).comp ((map vars_poly).comp (flatten E))

private theorem old_poly : ComputableInPolyTime old N N := binary_mul' (const 2) id'

private theorem idx_agrees (keys : Bank) (vs : List Nat) :
    @List.idxOf (List Nat) instBEqOfDecidableEq vs keys = keys.idxOf vs := by
  induction keys with
  | nil => rfl
  | cons head tail ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

theorem fresh_poly : ComputableInPolyTime (fun p : Bank × List Nat => fresh p.1 p.2)
    (encPair Bt K) N := by
  have index : ComputableInPolyTime (fun p : Bank × List Nat => p.1.idxOf p.2) (encPair Bt K) N :=
    (unary_to_binary.comp (idxOf K)).of_enc_eq (fun _ => by simp only [Function.comp_apply,idx_agrees])
  exact binary_add' (binary_mul' (const 2) index) (const 1)

theorem move_poly : ComputableInPolyTime move E E :=
  encAffineEquation_mk_polyTime N ((map old_poly).comp vars_poly) rhs_poly

theorem binding_poly : ComputableInPolyTime (fun p : Bank × List Nat => binding p.1 p.2)
    (encPair Bt K) E := by
  let rest := (map old_poly).comp (snd Bt K)
  exact encAffineEquation_mk_polyTime N (cons' fresh_poly rest) (const false)

attribute [local irreducible] fresh in
theorem row_poly : ComputableInPolyTime (fun p : Bank × Equations => row p.1 p.2) (encPair Bt G) R := by
  let ctx := fst (encPair Bt G) E
  let e := snd (encPair Bt G) E
  let input := ctx.fst'.prod (vars_poly.comp e)
  let reading := fresh_poly.comp input
  let sign := bool_not.comp (rhs_poly.comp e)
  have encode : ComputableInPolyTime
      (fun p : (Bank × Equations) × Eqn => (fresh p.1.1 p.2.vars,!p.2.rhs))
      (encPair (encPair Bt G) E) L :=
    (reading.prod sign).of_enc_eq (fun _ => rfl)
  exact mapWithInput (f := fun (p : Bank × Equations) (e : Eqn) => (fresh p.1 e.vars,!e.rhs))
    (snd Bt G) encode

attribute [local irreducible] bank binding move row in
theorem assemble_poly :
    ComputableInPolyTime (fun p : Problem => assemble p.1 p.2) P Q := by
  let ctx := encPair P Bt
  let input := fst P Bt
  let keys := snd P Bt
  let reading := (binding_poly.comp ((fst ctx K).snd'.prod (snd ctx K)))
  let links := mapWithInput (f := fun (p : Problem × Bank) vs => binding p.2 vs) keys reading
  let oldRows := (map move_poly).comp input.fst'
  let board := listAppend' oldRows links
  let clauses := mapWithInput (f := fun (p : Problem × Bank) es => row p.2 es) input.snd'
    (row_poly.comp ((fst ctx G).snd'.prod (snd ctx G)))
  exact (board.prod clauses).comp (id'.prod (bank_poly.comp (snd G (encList G))))

theorem compile_poly : ComputableInPolyTime compile P Q :=
  assemble_poly.comp ((fst G (encList G)).prod reduced_poly)

attribute [local irreducible] AffineClauseVolume.solve PrivateGroupProjection.solve in
theorem onSignals_poly (groupCap k cap : Nat) : ComputableInPolyTime (onSignals groupCap k cap) Q V := by
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) AffineClauseVolume.solve_poly
    (PrivateGroupProjection.solve_poly groupCap k cap) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases first : AffineClauseVolume.solve q <;> simp [onSignals,first]

attribute [local irreducible] PrivateGroupProjection.decideBlock onSignals compile in
theorem decideBlock_poly (groupCap k cap : Nat) : ComputableInPolyTime (decideBlock groupCap k cap) P V := by
  let second := (onSignals_poly groupCap k cap).comp compile_poly
  apply (optionElimWithInput (body := fun (_ : Problem) b => some b) PrivateGroupProjection.decideBlock_poly
    second ((optionSome B).comp (snd P B))).of_enc_eq
  intro q
  cases first : PrivateGroupProjection.decideBlock q <;> simp [decideBlock,first]

attribute [local irreducible] decideBlock PrivateGroupProjection.obstruction PrivateGroupMass.remainder in
theorem matching_poly (width groupCap k cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => matching width groupCap k cap p.1 p.2) QG B := by
  let q := fst Q C
  let g := snd Q C
  let rem := PrivateGroupMass.remainder_poly.comp (q.snd'.prod g)
  let outside := (CNF.computableInPolyTime_distinctVars N).comp rem
  let ctx := q.fst'.prod outside
  let frame := PrivateGroupMass.directions_poly.comp ctx
  let mass := (PrivateGroupMass.bill_poly width).comp (frame.prod g)
  let fits := beq mass (const (2^width))
  let answer := (decideBlock_poly groupCap k cap).comp
    (PrivateGroupProjection.obstruction_poly.comp (ctx.prod g))
  exact bool_and' fits (beq answer (const (some false)))

attribute [local irreducible] matching in
theorem eligible_poly (width groupCap k cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => eligible width groupCap k cap p.1 p.2) QG B := by
  have widths := allWithInput (test := fun (_ : Query × CNF Nat) r => decide (r.length ≤ width))
    (snd Q C) (unary_le' ((length_list L).comp (snd QG R)) (const (encOut := U) width))
  exact bool_and' widths (matching_poly width groupCap k cap)

def offer (groupCap k cap : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible 3 groupCap k cap q g then some (PrivateGroupMass.dropGroup q g) else none

def step (groupCap k cap : Nat) (q : Query) : Query :=
  let unique := q.2.dedup
  ((offer groupCap k cap q unique).orElse fun _ =>
    (SharedCoverMass.packets groupCap unique).findSome? (offer groupCap k cap q)).getD q

theorem step_eq (groupCap k cap : Nat) (q : Query) :
    step groupCap k cap q =
      ((PrivateGroupMass.candidates groupCap q.2).findSome? (offer groupCap k cap q)).getD q := by
  simp only [step,PrivateGroupMass.candidates,List.findSome?_cons]
  cases h : offer groupCap k cap q q.2.dedup <;> rfl

private theorem offer_sound {groupCap k cap : Nat} {q t : Query} {g : CNF Nat}
    (hit : offer groupCap k cap q g = some t) :
    eligible 3 groupCap k cap q g = true ∧ t = PrivateGroupMass.dropGroup q g := by
  by_cases yes : eligible 3 groupCap k cap q g = true
  · have same : PrivateGroupMass.dropGroup q g = t := by simpa [offer,yes] using hit
    exact ⟨yes,same.symm⟩
  · simp [offer,yes] at hit

theorem step_exact (groupCap k cap : Nat) (q : Query) :
    Satisfiable (step groupCap k cap q) ↔ Satisfiable q := by
  cases hit : (PrivateGroupMass.candidates groupCap q.2).findSome? (offer groupCap k cap q) with
  | none => simp [step_eq,hit]
  | some u =>
    obtain ⟨g,_,found⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨good,rfl⟩ := offer_sound found
    simpa [step_eq,hit] using eligible_exact good

theorem step_shape (groupCap k cap : Nat) (q : Query) :
    (step groupCap k cap q).1 = q.1 ∧ (step groupCap k cap q).2.Sublist q.2 := by
  cases hit : (PrivateGroupMass.candidates groupCap q.2).findSome? (offer groupCap k cap q) with
  | none => simp [step_eq,hit,List.Sublist.refl]
  | some t =>
    obtain ⟨g,_,found⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨_,rfl⟩ := offer_sound found
    simpa only [step_eq,hit,Option.getD_some] using (show
      (PrivateGroupMass.dropGroup q g).1 = q.1 ∧ (PrivateGroupMass.dropGroup q g).2.Sublist q.2 from
      ⟨rfl,List.filter_sublist⟩)

def close (groupCap k cap : Nat) (q : Query) := (step groupCap k cap)^[q.2.length] q

theorem iterate_shape (groupCap k cap : Nat) (q : Query) (i : Nat) :
    ((step groupCap k cap)^[i] q).1 = q.1 ∧ ((step groupCap k cap)^[i] q).2.Sublist q.2 := by
  induction i with
  | zero => exact ⟨rfl,List.Sublist.refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have shape := step_shape groupCap k cap ((step groupCap k cap)^[i] q)
    exact ⟨shape.1.trans ih.1,shape.2.trans ih.2⟩

theorem close_exact (groupCap k cap : Nat) (q : Query) :
    Satisfiable (close groupCap k cap q) ↔ Satisfiable q := by
  have kept (i : Nat) : Satisfiable ((step groupCap k cap)^[i] q) ↔ Satisfiable q := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact kept _

attribute [local irreducible] eligible PrivateGroupMass.remainder in
theorem offer_poly (groupCap k cap : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => offer groupCap k cap p.1 p.2) QG (encOption Q) := by
  let q := fst Q C
  let g := snd Q C
  let smaller := q.fst'.prod (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact (eligible_poly 3 groupCap k cap).ite ((optionSome Q).comp smaller) (const none)

attribute [local irreducible] offer SharedCoverMass.packets in
theorem step_poly (groupCap k cap : Nat) : ComputableInPolyTime (step groupCap k cap) Q Q := by
  let unique := (AutarkyProfile.dedup_poly R).comp (snd G C)
  let first := (offer_poly groupCap k cap).comp ((id' (encIn := Q)).prod unique)
  have later := findSome_poly ((SharedCoverMass.packets_poly groupCap).comp unique) (offer_poly groupCap k cap)
  let chosen := optionElimWithInput (body := fun (_ : Query) got => some got) first later
    ((optionSome Q).comp (snd Q Q))
  apply (optionGetDWithInput chosen id').of_enc_eq
  intro q
  cases h : offer groupCap k cap q q.2.dedup <;> simp [step,h]

attribute [local irreducible] step in
theorem close_poly (groupCap k cap : Nat) : ComputableInPolyTime (close groupCap k cap) Q Q := by
  let fuel := (length_list R).comp (snd G C)
  refine iterateWith (par := id) (step := fun (_ : Query) => step groupCap k cap) id' fuel id'
    ((step_poly groupCap k cap).comp (snd Q Q)) PolyBounded.self ?_
  intro q i _
  have shape := iterate_shape groupCap k cap q i
  have bits := length_encList_sublist R shape.2
  show (Q ((step groupCap k cap)^[i] q)).length ≤ (Q q).length
  simp only [length_encPair,shape.1]
  exact Nat.add_le_add_left bits _

def prepare (groupCap k cap : Nat) (q : Query) : Query :=
  close groupCap k cap (PrivateGroupProjection.prepare groupCap q)

theorem prepare_exact (groupCap k cap : Nat) (q : Query) :
    Satisfiable (prepare groupCap k cap q) ↔ Satisfiable q :=
  (close_exact groupCap k cap (PrivateGroupProjection.prepare groupCap q)).trans
    (PrivateGroupProjection.prepare_exact groupCap q)

theorem prepare_poly (groupCap k cap : Nat) : ComputableInPolyTime (prepare groupCap k cap) Q Q :=
  (close_poly groupCap k cap).comp (PrivateGroupProjection.prepare_poly groupCap)

def solve (groupCap k cap : Nat) (q : Query) : Option Bool :=
  (onSignals groupCap k cap (prepare groupCap k cap q)).orElse fun _ =>
    PrivateGroupProjection.solve groupCap k cap q

theorem solve_exact {groupCap k cap : Nat} {q : Query} {b : Bool}
    (hit : solve groupCap k cap q = some b) : b = true ↔ Satisfiable q := by
  cases first : onSignals groupCap k cap (prepare groupCap k cap q) with
  | none => exact PrivateGroupProjection.solve_exact (by simpa [solve,first] using hit)
  | some a =>
    have eq : a = b := by simpa [solve,first] using hit
    subst b
    exact (onSignals_exact first).trans (prepare_exact groupCap k cap q)

theorem solve_retains {groupCap k cap : Nat} {q : Query} {b : Bool}
    (old : PrivateGroupProjection.solve groupCap k cap q = some b) : solve groupCap k cap q = some b := by
  cases first : onSignals groupCap k cap (prepare groupCap k cap q) with
  | none => simp [solve,first,old]
  | some a =>
    have equal := Bool.eq_iff_iff.mpr
      (((onSignals_exact first).trans (prepare_exact groupCap k cap q)).trans
        (PrivateGroupProjection.solve_exact old).symm)
    simp [solve,first,equal]

attribute [local irreducible] onSignals PrivateGroupProjection.solve prepare in
theorem solve_poly (groupCap k cap : Nat) : ComputableInPolyTime (solve groupCap k cap) Q V := by
  let first := (onSignals_poly groupCap k cap).comp (prepare_poly groupCap k cap)
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) first
    (PrivateGroupProjection.solve_poly groupCap k cap) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases h : onSignals groupCap k cap (prepare groupCap k cap q) <;> simp [solve,h]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupProjection.Readings

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin

attribute [local irreducible] ComputableInPolyTime

def solve (groupCap k cap : Nat) (f : CNF Nat) : Option Bool :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.solve groupCap k cap (SharedStack.query f)

theorem solve_exact {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solve groupCap k cap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.solve_exact hit).trans
    (SharedStack.query_exact f)

theorem solve_retains {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : PrivateGroupProjection.solve groupCap k cap f = some b) : solve groupCap k cap f = some b :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.solve_retains old

attribute [local irreducible] AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.solve SharedStack.query in
theorem solve_poly (groupCap k cap : Nat) :
    ComputableInPolyTime (solve groupCap k cap) encCNF (encOption encBool) := by
  unfold solve
  exact (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.solve_poly groupCap k cap).comp
    SharedStack.query_poly

theorem P_eq_NP_of_positive_coverage {groupCap k cap : Nat}
    (covers : ∀ f ∈ ThreeSAT, solve groupCap k cap f = some true) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  let decision := fun f => (solve groupCap k cap f).getD false
  have time : ComputableInPolyTime decision encCNF encBool :=
    optionGetDWithInput (solve_poly groupCap k cap) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decision time _ enc
  intro f
  constructor
  · intro yes
    cases found : solve groupCap k cap f with
    | none => simp [decision,found] at yes
    | some b => exact (solve_exact found).mp (by simpa [decision,found] using yes)
  · intro positive
    simp [decision,covers f positive]

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupProjection.Readings

