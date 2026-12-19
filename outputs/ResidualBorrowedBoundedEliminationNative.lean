import ResidualBorrowedBoundedEliminationSolver
import ResidualTwoTerminalNative
import ResidualHornPairNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Names := encList N
private abbrev P := encPair F N
private abbrev O := encOption F

theorem mentions_poly : ComputableInPolyTime (fun p : Nat × Clause' => mentions p.1 p.2)
    (encPair N R) B := by
  let test : (Nat × Clause') → Literal Nat → Bool := fun p l => l.1 == p.1
  let head := (fst (encPair N R) L).fst'
  let lit := (snd (encPair N R) L).fst'
  exact anyWithInput (test := test) (snd N R) (beq lit head)

attribute [local irreducible] mentions in
theorem affected_poly : ComputableInPolyTime (fun p : Rows × Nat => affected p.1 p.2) P F := by
  let test : (Rows × Nat) → Clause' → Bool := fun p r => mentions p.2 r
  let v := (fst P R).snd'
  let r := snd P R
  exact filterWithInput (test := test) (fst F N) (mentions_poly.comp (v.prod r))

attribute [local irreducible] mentions in
private theorem static_poly : ComputableInPolyTime (fun p : Rows × Nat => static p.1 p.2) P F := by
  let test : (Rows × Nat) → Clause' → Bool := fun p r => !mentions p.2 r
  let v := (fst P R).snd'
  let r := snd P R
  exact filterWithInput (test := test) (fst F N) (bool_not.comp (mentions_poly.comp (v.prod r)))

private theorem subclause_poly :
    ComputableInPolyTime (fun p : Clause' × Clause' => CNF.Sparsification.subclause p.1 p.2)
      (encPair R R) B := by
  let q : (Clause' × Clause') → Literal Nat → Bool := fun p l => p.2.any (· == l)
  let goalRow := (fst (encPair R R) L).snd'
  let lit := snd (encPair R R) L
  let part : ((Clause' × Clause') × Literal Nat) → Literal Nat → Bool := fun p x => x == p.2
  let litGiven := (fst (encPair (encPair R R) L) L).snd'
  let scanned := snd (encPair (encPair R R) L) L
  have member : ComputableInPolyTime (fun p : (Clause' × Clause') × Literal Nat => q p.1 p.2)
      (encPair (encPair R R) L) B := anyWithInput (test := part) goalRow (beq scanned litGiven)
  exact allWithInput (test := q) (fst R R) member

private theorem dedup_lits_poly : ComputableInPolyTime (CNF.Sparsification.dedup (V := Nat)) R R := by
  let test : Clause' → (Literal Nat × Nat) → Bool := fun r p => r.idxOf p.1 == p.2
  let src := fst R (encPair L U)
  let entry := snd R (encPair L U)
  let index := idxOfWithInput src entry.fst'
  exact (map (fst L U)).comp (filterWithInput (test := test) (zipIdx L) (beq index entry.snd'))

private abbrev Indexed := Clause' × Nat
private abbrev I := encPair R U

attribute [local irreducible] CNF.Sparsification.subclause in
private theorem dedup_clauses_poly : ComputableInPolyTime (CNF.Sparsification.dedupClauses (V := Nat)) F F := by
  let check : (Rows × Indexed) → Indexed → Bool := fun p q =>
    !(decide (q.2 < p.2.2) && CNF.Sparsification.subclause q.1 p.2.1 &&
      CNF.Sparsification.subclause p.2.1 q.1)
  let prev := snd (encPair F I) I
  let current := (fst (encPair F I) I).snd'
  let earlier := unary_lt' prev.snd' current.snd'
  let subset1 := subclause_poly.comp (prev.fst'.prod current.fst')
  let subset2 := subclause_poly.comp (current.fst'.prod prev.fst')
  have allPrior : ComputableInPolyTime (fun p : Rows × Indexed => (p.1.zipIdx).all (check p))
      (encPair F I) B :=
    allWithInput (test := check) ((zipIdx R).comp (fst F I))
      (bool_not.comp (bool_and' (bool_and' earlier subset1) subset2))
  exact (map (fst R U)).comp (filterWithInput (test := fun (f : Rows) p => f.zipIdx.all (check (f,p))) (zipIdx R) allPrior)

attribute [local irreducible] CNF.Sparsification.subclause in
private theorem subsume_poly : ComputableInPolyTime (CNF.Sparsification.reduce (V := Nat)) F F := by
  let test : (Rows × Clause') → Clause' → Bool := fun p q =>
    !(CNF.Sparsification.subclause q p.2 && !CNF.Sparsification.subclause p.2 q)
  let old := snd (encPair F R) R
  let new := (fst (encPair F R) R).snd'
  let left := subclause_poly.comp (old.prod new)
  let right := subclause_poly.comp (new.prod old)
  have safe : ComputableInPolyTime (fun p : Rows × Clause' => p.1.all (test p)) (encPair F R) B :=
    allWithInput (test := test) (fst F R) (bool_not.comp (bool_and' left (bool_not.comp right)))
  exact filterWithInput (test := fun (f : Rows) r => f.all (test (f,r))) id' safe

attribute [local irreducible] CNF.Sparsification.reduce CNF.Sparsification.dedupClauses CNF.Sparsification.dedup in
theorem tidy_poly : ComputableInPolyTime tidy F F :=
  subsume_poly.comp (dedup_clauses_poly.comp
    ((map dedup_lits_poly).comp (filter (bool_not.comp HornPair.tautology_poly))))

private abbrev CoverInput := Rows × (Clause' × Clause')
private abbrev CoverEnc := encPair F (encPair R R)

theorem covered_poly : ComputableInPolyTime (fun p : CoverInput => covered p.1 p.2.1 p.2.2) CoverEnc B := by
  let litTest : (CoverInput × Clause') → Literal Nat → Bool :=
    fun p l => p.1.2.1.contains l || p.1.2.2.contains l
  let sides := (fst (encPair CoverEnc R) L).fst'.snd'
  let lit := snd (encPair CoverEnc R) L
  have allLits : ComputableInPolyTime (fun p : CoverInput × Clause' => p.2.all (litTest p))
      (encPair CoverEnc R) B :=
    allWithInput (test := litTest) (snd CoverEnc R) (bool_or' (contains sides.fst' lit) (contains sides.snd' lit))
  exact anyWithInput (test := fun (p : CoverInput) r => r.all (litTest (p,r))) (fst F (encPair R R)) allLits

private abbrev JoinInput := Rows × (Rows × Rows)
private abbrev JoinEnc := encPair F (encPair F F)
private abbrev JoinRow := JoinInput × Clause'
private abbrev UJoin := encPair JoinEnc R

attribute [local irreducible] covered in
theorem join_poly : ComputableInPolyTime (fun p : JoinInput => join p.1 p.2.1 p.2.2) JoinEnc F := by
  let u := fst UJoin R
  let s := snd UJoin R
  let l := u.snd'
  let base := u.fst'.fst'
  let test : JoinRow → Clause' → Bool := fun p r => !covered p.1.1 p.2 r
  let newRows := filterWithInput (test := test) (fst JoinEnc R).snd'.snd'
    (bool_not.comp (covered_poly.comp (base.prod (l.prod s))))
  let emit : JoinRow → Clause' → Clause' := fun p r => p.2 ++ r
  let emitPoly := listAppend' l s
  let combine : JoinInput → Clause' → Rows :=
    fun p r => (p.2.2.filter (fun s => !covered p.1 r s)).map (fun s => r ++ s)
  have rolled : ComputableInPolyTime (fun p : JoinInput × Clause' => combine p.1 p.2) UJoin F :=
    mapWithInput (f := emit) newRows emitPoly
  exact flatMapWithInput (f := combine) (snd F (encPair F F)).fst' rolled

attribute [local irreducible] affected static tidy join CNF.restrict in
theorem candidate_poly : ComputableInPolyTime (fun p : Rows × Nat => candidate p.1 p.2) P F := by
  let fixed := tidy_poly.comp static_poly
  let eliminated := affected_poly
  let pivot := snd F N
  let cofactor (b : Bool) := tidy_poly.comp (TwoTerminal.restrict_poly.comp (eliminated.prod (pivot.prod (const b))))
  let joined := join_poly.comp (fixed.prod ((cofactor false).prod (cofactor true)))
  exact listAppend' fixed (tidy_poly.comp joined)

private theorem vars_poly : ComputableInPolyTime (CNF.vars : Rows → List Nat) F Names :=
  (map (fst N B)).comp (flatten L)

private theorem width_poly (k : Nat) :
    ComputableInPolyTime (fun (f : Rows) => f.all (fun r => decide (r.length ≤ k))) F B := by
  let row := snd F R
  exact allWithInput (test := fun (_ : Rows) r => decide (r.length ≤ k)) id'
    (unary_le' ((length_list L).comp row) (const k))

theorem narrow_poly : ComputableInPolyTime narrow F B := width_poly 3

attribute [local irreducible] candidate narrow CNF.vars in
theorem attempt_poly : ComputableInPolyTime (fun p : Rows × Nat => attempt p.1 p.2) P O := by
  let frame := fst F N
  let names := vars_poly.comp frame
  let has := contains names (snd F N)
  let before := narrow_poly
  let after := before.comp candidate_poly
  let newLen := (length_list R).comp candidate_poly
  let oldLen := (length_list R).comp frame
  let fits := bool_and' after (unary_le' newLen oldLen)
  exact (bool_and' (before.comp frame) has).ite
    (fits.ite ((optionSome F).comp candidate_poly) (const none)) (const none)

theorem pivots_poly : ComputableInPolyTime pivots F Names :=
  (AutarkyProfile.dedup_poly N).comp vars_poly

attribute [local irreducible] pivots attempt in
theorem next_poly : ComputableInPolyTime next F O :=
  findSome_poly pivots_poly attempt_poly

attribute [local irreducible] next in
theorem step_poly : ComputableInPolyTime step F F :=
  optionGetDWithInput next_poly id'


private theorem literal_bit_bound {root f : Rows} (support : f.vars ⊆ root.vars)
    {r : Clause'} (hr : r ∈ f) {l : Literal Nat} (hl : l ∈ r) :
    (L l).length ≤ (F root).length := by
  have name : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩
  obtain ⟨old,inside,sign,seen⟩ := CNF.mem_vars.mp (support name)
  have lengthOld : (L (l.1,sign)).length ≤ (R old).length :=
    SizedListEncoding.length_elem_le (encA := L) (encL := R) old _ seen
  have lengthRow : (R old).length ≤ (F root).length :=
    SizedListEncoding.length_elem_le (encA := R) (encL := encList R) root old inside
  have same : (L l).length = (L (l.1,sign)).length := by
    change (encPair N B l).length = (encPair N B (l.1,sign)).length
    simp [encBool_apply]
  exact same.trans_le (lengthOld.trans lengthRow)

def stateBitBound (root : Rows) : Nat :=
  let n := (encCNF root).length
  n + n * (2 * (3 * (2 * n + 1)) + 1)

theorem state_bits_bound {root state : Rows} (count : state.length ≤ root.length)
    (support : state.vars ⊆ root.vars) (shape : state = root ∨ narrow state = true) :
    (F state).length ≤ stateBitBound root := by
  rcases shape with rfl | thin
  · exact Nat.le_add_right _ _
  · have rowSize (r : Clause') (hr : r ∈ state) :
        (R r).length ≤ 3 * (2 * (F root).length + 1) := by
      have one := length_encList_le L r (fun l hl => literal_bit_bound support hr hl)
      have w := (narrow_exact _).mp thin r hr
      exact one.trans (Nat.mul_le_mul_right _ w)
    have srcRows : root.length ≤ (F root).length :=
      SizedListEncoding.length_le (encA := R) (encL := encList R) root
    have output := length_encList_le R state rowSize
    exact output.trans
      ((Nat.mul_le_mul_right _ (count.trans srcRows)).trans (Nat.le_add_left _ _))

theorem state_bound_poly : PolyBounded (fun f : Rows => (F f).length) stateBitBound := by
  apply PolyBounded.of_forall_le 20 2
  intro f
  unfold stateBitBound
  change (F f).length + (F f).length * (2 * (3 * (2 * (F f).length + 1)) + 1) ≤
    20 * ((F f).length + 1)^2
  nlinarith

private def boundedState (root : Rows) (_ : Nat) (state : Rows) : Prop :=
  state.length ≤ root.length ∧ state.vars ⊆ root.vars ∧ (state = root ∨ narrow state = true)

private theorem preserve_bound {root f : Rows} {k : Nat} (prev : boundedState root k f) :
    boundedState root (k + 1) (step f) := by
  obtain ⟨count,names,shape⟩ := prev
  obtain ⟨_,short,sub,conforms⟩ := step_invariants f
  refine ⟨short.trans count,fun _ used => names (sub used),?_⟩
  rcases conforms with same | thin
  · rw [same]
    exact shape
  · exact Or.inr thin

theorem close_poly : ComputableInPolyTime close F F :=
  (iterate_spec ((length_list N).comp pivots_poly) id' step_poly boundedState
    (fun _ => ⟨le_rfl,fun _ h => h,Or.inl rfl⟩) (fun _ _ _ _ => preserve_bound)
    state_bound_poly (fun _ _ _ _ h => state_bits_bound h.1 h.2.1 h.2.2)).1

theorem close_binary_poly : ComputableInPolyTime binaryReady F B := width_poly 2

attribute [local irreducible] close binaryReady in
theorem try_raw_poly (rankCap localCap : Nat) : ComputableInPolyTime (tryRaw rankCap localCap) F (encOption B) := by
  let binary := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp close_poly)
  let fallback := (Reachable.tryCNF_poly rankCap localCap).comp close_poly
  exact (close_binary_poly.comp close_poly).ite binary fallback

#print axioms covered_poly
#print axioms candidate_poly
#print axioms attempt_poly
#print axioms step_poly
#print axioms state_bits_bound
#print axioms close_poly
#print axioms try_raw_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination
