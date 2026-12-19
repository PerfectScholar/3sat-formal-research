import ResidualAffineObservationRankPrivateGroupOverlap

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem)
open AffineClauseVolume (Query Satisfiable)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2400000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

def offer (width : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible width q g then some (PrivateGroupMass.dropGroup q g) else none

private theorem offer_some {width : Nat} {q t : Query} {g : CNF Nat}
    (hit : offer width q g = some t) : eligible width q g = true ∧ t = PrivateGroupMass.dropGroup q g := by
  by_cases accepted : eligible width q g = true
  · have eq : PrivateGroupMass.dropGroup q g = t := by simpa [offer,accepted] using hit
    exact ⟨accepted,eq.symm⟩
  · simp [offer,accepted] at hit

def step (width cap : Nat) (q : Query) : Query :=
  let unique := q.2.dedup
  ((offer width q unique).orElse fun _ =>
    (SharedCoverMass.packets cap unique).findSome? (offer width q)).getD q

theorem step_eq (width cap : Nat) (q : Query) :
    step width cap q = ((PrivateGroupMass.candidates cap q.2).findSome? (offer width q)).getD q := by
  simp only [step,PrivateGroupMass.candidates,List.findSome?_cons]
  cases h : offer width q q.2.dedup <;> rfl

theorem step_exact (width cap : Nat) (q : Query) : Satisfiable (step width cap q) ↔ Satisfiable q := by
  cases hit : (PrivateGroupMass.candidates cap q.2).findSome? (offer width q) with
  | none => simp [step_eq,hit]
  | some t =>
    obtain ⟨g,_,found⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨good,rfl⟩ := offer_some found
    simpa [step_eq,hit] using eligible_exact good

theorem step_shape (width cap : Nat) (q : Query) :
    (step width cap q).1 = q.1 ∧ (step width cap q).2.Sublist q.2 := by
  cases hit : (PrivateGroupMass.candidates cap q.2).findSome? (offer width q) with
  | none => simp [step_eq,hit,List.Sublist.refl]
  | some t =>
    obtain ⟨g,_,found⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨_,rfl⟩ := offer_some found
    simpa only [step_eq,hit,Option.getD_some] using (show
      (PrivateGroupMass.dropGroup q g).1 = q.1 ∧ (PrivateGroupMass.dropGroup q g).2.Sublist q.2 from
      ⟨rfl,List.filter_sublist⟩)

def close (width cap : Nat) (q : Query) : Query := (step width cap)^[q.2.length] q

theorem iterate_shape (width cap : Nat) (q : Query) (i : Nat) :
    ((step width cap)^[i] q).1 = q.1 ∧ ((step width cap)^[i] q).2.Sublist q.2 := by
  induction i with
  | zero => exact ⟨rfl,List.Sublist.refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have shape := step_shape width cap ((step width cap)^[i] q)
    exact ⟨shape.1.trans ih.1,shape.2.trans ih.2⟩

theorem close_exact (width cap : Nat) (q : Query) : Satisfiable (close width cap q) ↔ Satisfiable q := by
  have exactAt (i : Nat) : Satisfiable ((step width cap)^[i] q) ↔ Satisfiable q := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact exactAt _

theorem close_of_full_offer {width cap : Nat} {q : Query} (good : eligible width q q.2.dedup = true) :
    (close width cap q).2 = [] := by
  cases count : q.2.length with
  | zero =>
    have empty := List.length_eq_zero_iff.mp count
    simp [close,empty]
  | succ n =>
    have initial : (step width cap q).2 = [] := by
      simp [step,offer,good,PrivateGroupMass.dropGroup,PrivateGroupMass.remainder_all]
    unfold close
    rw [count,Function.iterate_succ_apply]
    exact List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
      List.not_mem_nil (initial ▸ (iterate_shape width cap (step width cap q) n).2.subset hc)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev K := encList N
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev O := encOption B
private abbrev X := encPair G K
private abbrev XR := encPair X R
private abbrev Req := encPair X C

theorem fullProjection_poly :
    ComputableInPolyTime (fun p : (Equations × List Nat) × Equations => fullProjection p.1.1 p.2 p.1.2)
      (encPair X G) B := by
  let ctx := fst X G
  let all := listAppend' (snd X G) ctx.fst'
  let subRank := rank_poly.comp (all.prod ctx.snd')
  let oldRank := rank_poly.comp ctx
  exact bool_and' (XORSAT.computableInPolyTime_solve.comp all) (beq subRank oldRank)

attribute [local irreducible] fullProjection PrivateGroupMass.charge PrivateGroupMass.directions in
theorem credit_poly (width : Nat) : ComputableInPolyTime
    (fun p : ((Equations × List Nat) × Clause Nat) × Clause Nat =>
      credit width p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair XR R) N := by
  let args := fst XR R
  let leaf := snd XR R
  let pair := listAppend' args.snd' leaf
  let denials := AffineClauseVolume.deny_poly.comp pair
  let uniform := fullProjection_poly.comp (args.fst'.prod denials)
  let distinct := bool_not.comp (beq args.snd' leaf)
  let delta := (PrivateGroupMass.charge_poly (2*width)).comp
    ((PrivateGroupMass.directions_poly.comp args.fst').prod pair)
  exact (bool_and' distinct uniform).ite delta (const 0)

attribute [local irreducible] credit in
theorem star_poly (width : Nat) : ComputableInPolyTime
    (fun p : ((Equations × List Nat) × CNF Nat) × Clause Nat => star width p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair Req R) N := by
  let ctx := fst (encPair Req R) R
  let each := (credit_poly width).comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd (encPair Req R) R))
  let data := fst Req R
  have mapped := mapWithInput
    (f := fun (p : ((Equations × List Nat) × CNF Nat) × Clause Nat) c =>
      credit width p.1.1.1 p.1.1.2 p.2 c) data.snd' each
  exact binary_sum.comp mapped

attribute [local irreducible] star PrivateGroupMass.directions PrivateGroupMass.bill in
theorem test_poly (width : Nat) : ComputableInPolyTime
    (fun p : (Equations × List Nat) × CNF Nat => test width p.1.1 p.1.2 p.2) Req B := by
  let den := fst X C
  let source := snd X C
  let mass := (PrivateGroupMass.bill_poly (2*width)).comp
    ((PrivateGroupMass.directions_poly.comp den).prod source)
  let query := fst Req N
  let inputs := fst (encPair Req N) R
  let hub := snd (encPair Req N) R
  let extra := (star_poly width).comp (inputs.fst'.prod hub)
  let compare := binary_lt' inputs.snd' (binary_add' (const (2^(2*width))) extra)
  have scan := anyWithInput
    (test := fun (p : ((Equations × List Nat) × CNF Nat) × Nat) c =>
      decide (p.2 < 2^(2*width) + star width p.1.1.1 p.1.1.2 p.1.2 c)) query.snd' compare
  exact scan.comp (id'.prod mass)

attribute [local irreducible] test PrivateGroupMass.remainder in
theorem eligible_poly (width : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => eligible width p.1 p.2) QG B := by
  let q := fst Q C
  let g := snd Q C
  let rest := PrivateGroupMass.remainder_poly.comp (q.snd'.prod g)
  let names := (CNF.computableInPolyTime_distinctVars N).comp rest
  let ready := (test_poly width).comp ((q.fst'.prod names).prod g)
  have widths := allWithInput (test := fun (_ : Query × CNF Nat) r => decide (r.length ≤ width))
    g (unary_le' ((length_list L).comp (snd QG R)) (const (encOut := U) width))
  exact bool_and' widths ready

attribute [local irreducible] eligible PrivateGroupMass.remainder in
theorem offer_poly (width : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => offer width p.1 p.2) QG (encOption Q) := by
  let q := fst Q C
  let g := snd Q C
  let smaller := q.fst'.prod (PrivateGroupMass.remainder_poly.comp (q.snd'.prod g))
  exact (eligible_poly width).ite ((optionSome Q).comp smaller) (const none)

attribute [local irreducible] offer SharedCoverMass.packets in
theorem step_poly (width cap : Nat) : ComputableInPolyTime (step width cap) Q Q := by
  let unique := (AutarkyProfile.dedup_poly R).comp (snd G C)
  let first := (offer_poly width).comp ((id' (encIn := Q)).prod unique)
  have later := findSome_poly ((SharedCoverMass.packets_poly cap).comp unique) (offer_poly width)
  let chosen := optionElimWithInput (body := fun (_ : Query) got => some got) first later
    ((optionSome Q).comp (snd Q Q))
  apply (optionGetDWithInput chosen id').of_enc_eq
  intro q
  cases h : offer width q q.2.dedup <;> simp [step,h]

attribute [local irreducible] step in
theorem close_poly (width cap : Nat) : ComputableInPolyTime (close width cap) Q Q := by
  let fuel := (length_list R).comp (snd G C)
  refine iterateWith (par := id) (step := fun (_ : Query) => step width cap) id' fuel id'
    ((step_poly width cap).comp (snd Q Q)) PolyBounded.self ?_
  intro q i _
  have shape := iterate_shape width cap q i
  have bits := length_encList_sublist R shape.2
  show (Q ((step width cap)^[i] q)).length ≤ (Q q).length
  simp only [length_encPair,shape.1]
  exact Nat.add_le_add_left bits _

def prepare (groupCap : Nat) (q : Query) : Query := close 3 groupCap (PrivateGroupMass.prepare groupCap q)

theorem prepare_exact (groupCap : Nat) (q : Query) : Satisfiable (prepare groupCap q) ↔ Satisfiable q :=
  (close_exact 3 groupCap (PrivateGroupMass.prepare groupCap q)).trans (PrivateGroupMass.prepare_exact groupCap q)

theorem prepare_poly (groupCap : Nat) : ComputableInPolyTime (prepare groupCap) Q Q :=
  (close_poly 3 groupCap).comp (PrivateGroupMass.prepare_poly groupCap)

def solve (groupCap k cap : Nat) (q : Query) : Option Bool :=
  (Absorbed.finish k cap (prepare groupCap q)).orElse fun _ => PrivateGroupMass.solve groupCap k cap q

theorem solve_exact {groupCap k cap : Nat} {q : Query} {b : Bool}
    (hit : solve groupCap k cap q = some b) : b = true ↔ Satisfiable q := by
  cases first : Absorbed.finish k cap (prepare groupCap q) with
  | none => exact PrivateGroupMass.solve_exact (by simpa [solve,first] using hit)
  | some a =>
    have eq : a = b := by simpa [solve,first] using hit
    subst b
    exact (Absorbed.finish_exact first).trans (prepare_exact groupCap q)

theorem solve_retains {groupCap k cap : Nat} {q : Query} {b : Bool}
    (old : PrivateGroupMass.solve groupCap k cap q = some b) : solve groupCap k cap q = some b := by
  cases first : Absorbed.finish k cap (prepare groupCap q) with
  | none => simp [solve,first,old]
  | some a =>
    have equal := Bool.eq_iff_iff.mpr
      (((Absorbed.finish_exact first).trans (prepare_exact groupCap q)).trans
        (PrivateGroupMass.solve_exact old).symm)
    simp [solve,first,equal]

theorem solve_of_cleared {groupCap k cap : Nat} {q : Query}
    (empty : (prepare groupCap q).2 = []) (sat : Satisfiable q) :
    solve groupCap k cap q = some true := by
  obtain ⟨a,ha,_⟩ := (prepare_exact groupCap q).mpr sat
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩
  simp [solve,Absorbed.finish,empty,yes]

attribute [local irreducible] Absorbed.finish PrivateGroupMass.solve prepare in
theorem solve_poly (groupCap k cap : Nat) : ComputableInPolyTime (solve groupCap k cap) Q O := by
  let first := (Absorbed.finish_poly k cap).comp (prepare_poly groupCap)
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) first
    (PrivateGroupMass.solve_poly groupCap k cap) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases h : Absorbed.finish k cap (prepare groupCap q) <;> simp [solve,h]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupOverlap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin

attribute [local irreducible] ComputableInPolyTime

def solve (groupCap k cap : Nat) (f : CNF Nat) : Option Bool :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap.solve groupCap k cap (SharedStack.query f)

theorem solve_exact {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solve groupCap k cap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap.solve_exact hit).trans
    (SharedStack.query_exact f)

theorem solve_retains {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : PrivateGroupMass.solve groupCap k cap f = some b) : solve groupCap k cap f = some b :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap.solve_retains old

attribute [local irreducible] AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap.solve SharedStack.query in
theorem solve_poly (groupCap k cap : Nat) :
    ComputableInPolyTime (solve groupCap k cap) encCNF (encOption encBool) := by
  unfold solve
  exact (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap.solve_poly groupCap k cap).comp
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

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupOverlap

