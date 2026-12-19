import ResidualAffineObservationRankPrivateGroupMass
import ResidualAffinePhaseMaskSharedCoverNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn)
open AffineClauseVolume (Query Satisfiable)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

def candidates (cap : Nat) (f : CNF Nat) : List (CNF Nat) :=
  let unique := f.dedup
  unique :: SharedCoverMass.packets cap unique

theorem candidates_inside {cap : Nat} {f g : CNF Nat} (used : g ∈ candidates cap f) :
    g ⊆ f := by
  intro c hc
  rcases List.mem_cons.mp used with first | later
  · exact List.mem_dedup.mp (first ▸ hc)
  · exact List.mem_dedup.mp ((SharedCoverMass.packets_mem.mp later).2.subset hc)

def offer (width : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible width q g then some (dropGroup q g) else none

private theorem offer_some {width : Nat} {q t : Query} {g : CNF Nat}
    (hit : offer width q g = some t) : eligible width q g = true ∧ t = dropGroup q g := by
  by_cases e : eligible width q g = true
  · have eq : dropGroup q g = t := by simpa [offer,e] using hit
    exact ⟨e,eq.symm⟩
  · simp [offer,e] at hit

def step (width cap : Nat) (q : Query) : Query :=
  let unique := q.2.dedup
  ((offer width q unique).orElse fun _ =>
    (SharedCoverMass.packets cap unique).findSome? (offer width q)).getD q

theorem step_eq (width cap : Nat) (q : Query) :
    step width cap q = ((candidates cap q.2).findSome? (offer width q)).getD q := by
  simp only [step,candidates,List.findSome?_cons]
  cases h : offer width q q.2.dedup <;> rfl

theorem step_exact (width cap : Nat) (q : Query) : Satisfiable (step width cap q) ↔ Satisfiable q := by
  cases hit : (candidates cap q.2).findSome? (offer width q) with
  | none => simp [step_eq,hit]
  | some t =>
    obtain ⟨g,_,go⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨good,rfl⟩ := offer_some go
    simpa [step_eq,hit] using eligible_exact good

theorem step_shape (width cap : Nat) (q : Query) :
    (step width cap q).1 = q.1 ∧ (step width cap q).2.Sublist q.2 := by
  cases hit : (candidates cap q.2).findSome? (offer width q) with
  | none => simp [step_eq,hit,List.Sublist.refl]
  | some t =>
    obtain ⟨g,_,go⟩ := List.exists_of_findSome?_eq_some hit
    obtain ⟨_,rfl⟩ := offer_some go
    simpa only [step_eq,hit,Option.getD_some] using
      (show (dropGroup q g).1 = q.1 ∧ (dropGroup q g).2.Sublist q.2 from ⟨rfl,List.filter_sublist⟩)

theorem step_decreases {width cap : Nat} {q : Query} (move : step width cap q ≠ q) :
    (step width cap q).2.length < q.2.length := by
  have shape := step_shape width cap q
  by_contra! failed
  exact move (Prod.ext shape.1 (shape.2.eq_of_length (Nat.le_antisymm shape.2.length_le failed)))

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
  have run (i : Nat) : Satisfiable ((step width cap)^[i] q) ↔ Satisfiable q := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact run _

private theorem fixed_after (width cap : Nat) (q : Query) (i : Nat) (budget : q.2.length ≤ i) :
    step width cap ((step width cap)^[i] q) = (step width cap)^[i] q := by
  induction i generalizing q with
  | zero =>
    change step width cap q = q
    by_contra moved
    have less := step_decreases moved
    omega
  | succ i ih =>
    by_cases fixed : step width cap q = q
    · simpa [Function.iterate_fixed fixed] using fixed
    · rw [Function.iterate_succ_apply]
      have less := step_decreases fixed
      exact ih _ (by omega)

theorem close_fixed (width cap : Nat) (q : Query) :
    step width cap (close width cap q) = close width cap q :=
  fixed_after width cap q _ le_rfl

theorem remainder_all (f : CNF Nat) : remainder f f.dedup = [] := by
  exact List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
    (mem_remainder.mp hc).2 (List.mem_dedup.mpr (mem_remainder.mp hc).1)

theorem clear_of_global_bill {width cap : Nat} {q : Query}
    (fits : ∀ c ∈ q.2, c.length ≤ width)
    (low : bill width (homogeneous q.1) q.2.dedup < 2^width) :
    (close width cap q).2 = [] := by
  cases count : q.2.length with
  | zero =>
    have empty := List.length_eq_zero_iff.mp count
    simp [close,empty]
  | succ n =>
    have notNil : q.2 ≠ [] := by intro h; simp [h] at count
    have widths : (q.2.dedup.all fun c => decide (c.length ≤ width)) = true :=
      List.all_eq_true.mpr fun c hc => decide_eq_true (fits c (List.mem_dedup.mp hc))
    have good : eligible width q q.2.dedup = true := by
      simp [eligible,notNil,widths,remainder_all,directions,AffineTriangularPivots.cold]
      exact low
    have initial : (step width cap q).2 = [] := by
      simp [step_eq,candidates,offer,good,dropGroup,remainder_all]
    unfold close
    rw [count,Function.iterate_succ_apply]
    exact List.eq_nil_iff_forall_not_mem.mpr fun c hc =>
      List.not_mem_nil (initial ▸ (iterate_shape width cap (step width cap q) n).2.subset hc)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev G := encSystem
private abbrev Q := encPair G C
private abbrev QG := encPair Q C
private abbrev K := encList N
private abbrev O := encOption B

theorem directions_poly : ComputableInPolyTime
    (fun p : AffineRows.Equations × List Nat => directions p.1 p.2) (encPair G K) G :=
  listAppend' (AffineTriangularPivots.cold_poly.comp (snd G K))
    (AffineDenialFusion.PhaseCover.Adaptive.Orbit.kernel_poly.comp (fst G K))

theorem charge_poly (width : Nat) :
    ComputableInPolyTime (fun p : AffineRows.Equations × Clause Nat => charge width p.1 p.2)
      (encPair G R) N := by
  let cols := (map (fst N B)).comp (snd G R)
  let zeros := AffineTriangularPivots.cold_poly.comp cols
  let rank := (length_list encEqn).comp (AffineRelativeBasis.select_poly.comp ((fst G R).prod zeros))
  exact binary_pow' (const 2) (unary_sub' (const width) rank)

theorem bill_poly (width : Nat) :
    ComputableInPolyTime (fun p : AffineRows.Equations × CNF Nat => bill width p.1 p.2)
      (encPair G C) N := by
  have each := (charge_poly width).comp ((fst (encPair G C) R).fst'.prod (snd (encPair G C) R))
  exact binary_sum.comp (mapWithInput (f := fun (p : AffineRows.Equations × CNF Nat) r => charge width p.1 r)
    (snd G C) each)

theorem remainder_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => remainder p.1 p.2) (encPair C C) C := by
  let ctx := encPair C C
  let found := contains (fst ctx R).snd' (snd ctx R)
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => !(p.2.contains r))
    (fst C C) (bool_not.comp found)

attribute [local irreducible] directions bill remainder in
theorem eligible_poly (width : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => eligible width p.1 p.2) QG B := by
  let g := snd Q C
  let q := fst Q C
  let remaining := remainder_poly.comp (q.snd'.prod g)
  let exterior := (CNF.computableInPolyTime_distinctVars N).comp remaining
  let frame := directions_poly.comp (q.fst'.prod exterior)
  let budget := binary_lt' ((bill_poly width).comp (frame.prod g)) (const (2^width))
  let present := bool_not.comp ((listIsEmpty' R).comp g)
  have static := allWithInput (test := fun (_ : Query × CNF Nat) r => decide (r.length ≤ width))
    g (unary_le' ((length_list L).comp (snd QG R)) (const (encOut := U) width))
  exact bool_and' (bool_and' present static) budget

attribute [local irreducible] eligible remainder in
theorem offer_poly (width : Nat) :
    ComputableInPolyTime (fun p : Query × CNF Nat => offer width p.1 p.2) QG (encOption Q) := by
  let q := fst Q C
  let g := snd Q C
  let smaller := q.fst'.prod (remainder_poly.comp (q.snd'.prod g))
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

def prepare (groupCap : Nat) (q : Query) : Query := close 3 groupCap (PrivateDirection.prepare q)

theorem prepare_exact (groupCap : Nat) (q : Query) : Satisfiable (prepare groupCap q) ↔ Satisfiable q :=
  (close_exact 3 groupCap (PrivateDirection.prepare q)).trans (PrivateDirection.prepare_exact q)

theorem prepare_poly (groupCap : Nat) : ComputableInPolyTime (prepare groupCap) Q Q :=
  (close_poly 3 groupCap).comp PrivateDirection.prepare_poly

def solve (groupCap k cap : Nat) (q : Query) : Option Bool :=
  (Absorbed.finish k cap (prepare groupCap q)).orElse fun _ => PrivateDirection.solve k cap q

theorem solve_exact {groupCap k cap : Nat} {q : Query} {b : Bool} (hit : solve groupCap k cap q = some b) :
    b = true ↔ Satisfiable q := by
  cases first : Absorbed.finish k cap (prepare groupCap q) with
  | none => exact PrivateDirection.solve_exact (by simpa [solve,first] using hit)
  | some a =>
    have eq : a = b := by simpa [solve,first] using hit
    subst b
    exact (Absorbed.finish_exact first).trans (prepare_exact groupCap q)

theorem solve_retains {groupCap k cap : Nat} {q : Query} {b : Bool}
    (old : PrivateDirection.solve k cap q = some b) : solve groupCap k cap q = some b := by
  cases first : Absorbed.finish k cap (prepare groupCap q) with
  | none => simp [solve,first,old]
  | some a =>
    have equal := Bool.eq_iff_iff.mpr
      (((Absorbed.finish_exact first).trans (prepare_exact groupCap q)).trans
        (PrivateDirection.solve_exact old).symm)
    simp [solve,first,equal]

theorem solve_of_cleared {groupCap k cap : Nat} {q : Query}
    (empty : (prepare groupCap q).2 = []) (sat : Satisfiable q) :
    solve groupCap k cap q = some true := by
  obtain ⟨a,ha,_⟩ := (prepare_exact groupCap q).mpr sat
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩
  simp [solve,Absorbed.finish,empty,yes]

attribute [local irreducible] Absorbed.finish PrivateDirection.solve prepare in
theorem solve_poly (groupCap k cap : Nat) : ComputableInPolyTime (solve groupCap k cap) Q O := by
  let first := (Absorbed.finish_poly k cap).comp (prepare_poly groupCap)
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) first
    (PrivateDirection.solve_poly k cap) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases h : Absorbed.finish k cap (prepare groupCap q) <;> simp [solve,h]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin

attribute [local irreducible] ComputableInPolyTime

def solve (groupCap k cap : Nat) (f : CNF Nat) : Option Bool :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass.solve groupCap k cap (SharedStack.query f)

theorem solve_exact {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solve groupCap k cap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass.solve_exact hit).trans
    (SharedStack.query_exact f)

theorem solve_retains {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (old : PrivateDirection.solve k cap f = some b) : solve groupCap k cap f = some b :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass.solve_retains old

attribute [local irreducible] AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass.solve SharedStack.query in
theorem solve_poly (groupCap k cap : Nat) :
    ComputableInPolyTime (solve groupCap k cap) encCNF (encOption encBool) := by
  unfold solve
  exact (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupMass.solve_poly groupCap k cap).comp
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

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupMass

