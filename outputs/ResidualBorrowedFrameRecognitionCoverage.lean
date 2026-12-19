import ResidualBorrowedFrameRecognition
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

private theorem reads_enter (count a i : Nat) : isEntrance (enter count a i) = true ∧
    ingress (enter count a i) = (a,gate count a i) := by
  constructor <;> rfl

private theorem reads_exit (count : Nat) (e : Arc) (i : Nat) :
    isEntrance (exit count e i) = false ∧ isNegative (exit count e i) = true ∧
      endpoints (exit count e i) = (gate count e.1 i,e.2) := by
  constructor
  · rfl
  · constructor <;> rfl

theorem entry_in_expand {count : Nat} {es : List Arc} {p : Arc}
    (seen : p ∈ entrances (expand count es)) :
    ∃ a ∈ tails es, ∃ i < count, p = (a,gate count a i) := by
  obtain ⟨r,used,shape,eq⟩ := entrances_mem.mp seen
  rcases expanded_clauses used with ⟨a,ha,i,hi,rfl⟩ | ⟨e,_,i,_,rfl⟩
  · exact ⟨a,ha,i,hi,eq.symm.trans (reads_enter count a i).2⟩
  · rw [(reads_exit count e i).1] at shape
    contradiction

private theorem public_expand_name {count : Nat} {es : List Arc} {x : Nat} (hx : Public x) :
    VisibleIn (expand count es) x := by
  apply Bool.eq_false_iff.mpr
  intro marked
  obtain ⟨p,hp,label⟩ := (internal_exact _ _).mp marked
  obtain ⟨a,_,i,_,rfl⟩ := entry_in_expand hp
  have same : gate count a i = x := label
  subst x
  rcases hx with off | short
  · exact off (by unfold gate; omega)
  · unfold gate at short
    omega

private theorem expanded_parent {count : Nat} {es : List Arc} {a i : Nat} (ha : a ∈ tails es) (hi : i < count) :
    parent (entrances (expand count es)) (gate count a i) = some a := by
  have raw : (a,gate count a i) ∈ entrances (expand count es) :=
    entrances_mem.mpr ⟨enter count a i,enter_used ha hi,(reads_enter count a i).1,(reads_enter count a i).2⟩
  obtain ⟨b,lookup⟩ := parent_exists raw
  obtain ⟨x,_,j,hj,name⟩ := entry_in_expand (parent_is_entrance lookup)
  have hnames : b = x := congrArg Prod.fst name
  have hcodes : gate count a i = gate count x j := congrArg Prod.snd name
  have equal := (code_injective hi hj hcodes).1
  simpa [hnames,← equal] using lookup

theorem recognizes_expanded_frame (count : Nat) (es : List Arc) {ms : CNF Nat}
    (names : ∀ e ∈ es, Public e.1 ∧ Public e.2) (scope : VisibleFormula ms) :
    checked (expand count es) ms = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,List.all_eq_true.mpr ?_⟩
    · have pin : VisibleIn (expand count es) 3 := public_expand_name (by unfold Public; decide)
      change internal _ _ = false at pin
      rw [pin]
      rfl
    · intro r hr
      apply List.all_eq_true.mpr
      intro l hl
      have fact := public_expand_name (count := count) (es := es) (scope r hr l hl)
      change internal _ _ = false at fact
      rw [fact]
      rfl
  · apply List.all_eq_true.mpr
    intro r used
    rcases expanded_clauses used with ⟨a,ha,i,hi,rfl⟩ | ⟨e,he,i,_,rfl⟩
    · obtain ⟨e,he,equal⟩ := List.mem_map.mp (List.mem_dedup.mp ha)
      have visible : internal (entrances (expand count es)) a = false :=
        public_expand_name (equal ▸ (names e he).1)
      rw [rowAllowed,ite_eq_left (reads_enter count a i).1]
      dsimp only
      rw [(reads_enter count a i).2,visible,expanded_parent ha hi]
      simp
    · have visible : internal (entrances (expand count es)) e.2 = false :=
        public_expand_name ((names e he).2)
      have notEntrance : isEntrance (exit count e i) ≠ true := by rw [(reads_exit count e i).1]; decide
      rw [rowAllowed,ite_eq_right notEntrance]
      dsimp only
      rw [(reads_exit count e i).2.1,(reads_exit count e i).2.2,visible,Bool.and_false]
      rfl

theorem recovered_projection_agrees (count : Nat) (es : List Arc) {ms : CNF Nat} (omitted : List Key)
    (names : ∀ e ∈ es, Public e.1 ∧ Public e.2) (scope : VisibleFormula ms) :
    After (compress (expand count es) omitted) ms omitted ↔
      After (projectedFrame count es omitted) ms omitted := by
  have recognized := recognizes_expanded_frame count es names scope
  have fromRaw := reduce_after_exact (expand count es) ms omitted
  simp only [reduce,recognized,ite_true] at fromRaw
  exact fromRaw.symm.trans (projected_after_exact count es omitted names scope)

private def twoEntrances : CNF Nat :=
  [[(0,false),(9,true)],[(1,false),(9,true)],[(9,false),(2,false)]]

private def badModel (x : Nat) : Bool := (x == 1) || (x == 2)

theorem rejects_two_distinct_entrances : checked twoEntrances [] = false := by decide +kernel

theorem ignoring_second_entrance_loses_constraint :
    (compress twoEntrances []).eval badModel = true ∧
    ¬ ∃ a, twoEntrances.eval a = true ∧ ∀ x, VisibleIn twoEntrances x → a x = badModel x := by
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨a,model,agrees⟩
  have one : a 1 = true := agrees 1 (by change internal _ _ = false; decide +kernel)
  have two : a 2 = true := agrees 2 (by change internal _ _ = false; decide +kernel)
  have on := (CNF.eval_eq_true_iff ..).mp model [(1,false),(9,true)]
    (by simp [twoEntrances])
  have off := (CNF.eval_eq_true_iff ..).mp model [(9,false),(2,false)]
    (by simp [twoEntrances])
  simp [Clause.eval_cons,Clause.eval_nil,one] at on
  simp [Clause.eval_cons,Clause.eval_nil,two,on] at off

private theorem sat_transport {scope : Nat → Prop} {f g ms : CNF Nat}
    (law : TransfersOver scope f g) (pin : scope (positive 3).1) (names : FormulaOver scope ms) :
    (pinned f (positive 3) ++ ms).Satisfiable → (pinned g (positive 3) ++ ms).Satisfiable := by
  rintro ⟨a,sat⟩
  simp only [CNF.eval_append,pinned,CNF.eval_cons,Bool.and_eq_true_iff] at sat
  obtain ⟨⟨p,body⟩,other⟩ := sat
  obtain ⟨b,bb,agrees⟩ := law a body
  refine ⟨b,?_⟩
  simp only [CNF.eval_append,pinned,CNF.eval_cons,Bool.and_eq_true_iff]
  have hp : Clause.eval b [positive 3] = true := by
    have unit : a (positive 3).1 = (positive 3).2 := by simpa [Clause.eval_cons,Clause.eval_nil] using p
    have truePin := (agrees (positive 3).1 pin).trans unit
    simpa [Clause.eval_cons,Clause.eval_nil] using truePin
  refine ⟨⟨hp,bb⟩,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp other r used)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees l.1 (names r used l hl)).trans truth⟩

private theorem width_matches {f ms : CNF Nat} (thin : Binary f) :
    (∀ r ∈ pinned f (positive 3) ++ ms,r.length ≤ 3) ↔ ∀ r ∈ ms,r.length ≤ 3 := by
  constructor
  · intro width r used
    exact width r (List.mem_append_right _ used)
  · intro width r used
    rcases List.mem_append.mp used with left | right
    · rcases List.mem_cons.mp left with rfl | frame
      · exact (by decide : (1 : Nat) ≤ 3)
      · exact (thin r frame).trans (by decide)
    · exact width r right

theorem reduced_ThreeSAT_exact (f ms : CNF Nat) (omitted : List Key) :
    (pinned (reduce f ms omitted) (positive 3) ++ retained omitted ms) ∈ ThreeSAT ↔
      (pinned (retained omitted f) (positive 3) ++ retained omitted ms) ∈ ThreeSAT := by
  cases recognized : checked f ms
  · simp [reduce,recognized]
  · have same := recognized_frame_models recognized omitted
    have data : FormulaOver (VisibleIn f) (retained omitted ms) := by
      intro r hr
      exact checked_scope recognized r (retained_mem.mp hr).1
    have pin := checked_pin recognized
    simp only [reduce,recognized,ite_true,ThreeSAT,Set.mem_ofPred_eq,
      width_matches same.leftBinary,width_matches same.rightBinary]
    exact and_congr_right fun _ =>
      ⟨sat_transport same.backward pin data,sat_transport same.forward pin data⟩

def tryAfter (rankCap localCap : Nat) (f ms : CNF Nat) (omitted : List Key) : Option Bool :=
  Reachable.tryCNF rankCap localCap (pinned (reduce f ms omitted) (positive 3) ++ retained omitted ms)

theorem try_after_exact {rankCap localCap : Nat} {f ms : CNF Nat} {omitted : List Key} {b : Bool}
    (result : tryAfter rankCap localCap f ms omitted = some b) :
    b = true ↔ (pinned (retained omitted f) (positive 3) ++ retained omitted ms) ∈ ThreeSAT :=
  (Reachable.tryCNF_exact result).trans (reduced_ThreeSAT_exact f ms omitted)


def frameCandidate (r : Key) : Bool := isEntrance r || isNegative r

def preprocess (f : CNF Nat) : CNF Nat :=
  let frame := f.filter frameCandidate
  let mixed := f.filter (fun r => !frameCandidate r)
  reduce frame mixed [] ++ mixed

private theorem same_clauses_ThreeSAT {f g : CNF Nat} (mem : ∀ r, r ∈ f ↔ r ∈ g) :
    f ∈ ThreeSAT ↔ g ∈ ThreeSAT := by
  change (∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable ↔ (∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable
  refine and_congr ⟨fun h r hr => h r ((mem r).mpr hr),fun h r hr => h r ((mem r).mp hr)⟩ ?_
  have directions {p q : CNF Nat} (lift : ∀ r ∈ q,r ∈ p) : p.Satisfiable → q.Satisfiable := by
    rintro ⟨a,model⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (lift r hr)⟩
  exact ⟨directions (fun r => (mem r).mpr),directions (fun r => (mem r).mp)⟩

private theorem unpinned_transport {boundary : Nat → Prop} {f g ms : CNF Nat}
    (law : TransfersOver boundary f g) (names : FormulaOver boundary ms) :
    (f ++ ms).Satisfiable → (g ++ ms).Satisfiable := by
  rintro ⟨a,sat⟩
  simp only [CNF.eval_append,Bool.and_eq_true_iff] at sat
  obtain ⟨b,bb,agrees⟩ := law a sat.1
  refine ⟨b,?_⟩
  simp only [CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨bb,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat.2 r used)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees l.1 (names r used l hl)).trans truth⟩

private theorem unpinned_width {f ms : CNF Nat} (thin : Binary f) :
    (∀ r ∈ f ++ ms,r.length ≤ 3) ↔ ∀ r ∈ ms,r.length ≤ 3 := by
  constructor
  · intro width r used
    exact width r (List.mem_append_right _ used)
  · intro width r used
    rcases List.mem_append.mp used with left | right
    · exact (thin r left).trans (by decide)
    · exact width r right

theorem preprocessing_exact (f : CNF Nat) : preprocess f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  let frame := f.filter frameCandidate
  let mixed := f.filter (fun r => !frameCandidate r)
  have partition : frame ++ mixed ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
    apply same_clauses_ThreeSAT
    intro r
    cases h : frameCandidate r <;> simp [frame,mixed,h]
  change reduce frame mixed [] ++ mixed ∈ ThreeSAT ↔ f ∈ ThreeSAT
  rw [← partition]
  cases ok : checked frame mixed
  · simp [reduce,ok,retained]
  · have eq := recognized_frame_models ok []
    have same : ModelsOver (VisibleIn frame) frame (compress frame []) := by simpa [retained] using eq
    have law := checked_scope ok
    simp only [reduce,ok,ite_true,ThreeSAT,Set.mem_ofPred_eq,
      unpinned_width same.leftBinary,unpinned_width same.rightBinary]
    exact and_congr_right fun _ =>
      ⟨unpinned_transport same.backward law,unpinned_transport same.forward law⟩

def tryRaw (rankCap localCap : Nat) (f : CNF Nat) : Option Bool :=
  Reachable.tryCNF rankCap localCap (preprocess f)

theorem try_raw_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (result : tryRaw rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (Reachable.tryCNF_exact result).trans (preprocessing_exact f)

private def rawFixture : CNF Nat :=
  [[(12,false),(19,true)],[(14,false),(19,false)],[(14,false),(12,false)],[(12,true)],[(14,true)]]

theorem raw_fixture_projection :
    preprocess rawFixture = [[(12,false),(14,false)],[(12,true)],[(14,true)]] := by decide +kernel

#print axioms entry_in_expand
#print axioms recognizes_expanded_frame
#print axioms recovered_projection_agrees
#print axioms rejects_two_distinct_entrances
#print axioms ignoring_second_entrance_loses_constraint
#print axioms reduced_ThreeSAT_exact
#print axioms try_after_exact
#print axioms preprocessing_exact
#print axioms try_raw_exact
#print axioms raw_fixture_projection

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized
