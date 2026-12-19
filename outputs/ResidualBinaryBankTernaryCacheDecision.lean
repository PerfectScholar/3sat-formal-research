import ResidualBinaryBankTernaryCache
import ResidualBinaryBankLearnedFrameNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows localProjection)
open BoundaryStates (MajorityClosed)

set_option maxHeartbeats 1120000
set_option maxRecDepth 12500

def banksWith (es : List Evidence) (p : Input) : Banks :=
  let base := exterior es p.2
  (JointPivot.pool p).map (base ++ ·)

theorem banksWith_size (es : List Evidence) (p : Input) : (banksWith es p).length ≤ 4 := by
  simp [banksWith,JointPivot.pool]

theorem banksWith_width {p : Input} (shape : p.1.IsExactThreeDistinct) :
    ∀ f ∈ banksWith (catalogue p.1) p, ∀ r ∈ f, r.length ≤ 2 := by
  intro f hf c hc
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  rcases List.mem_append.mp hc with frame | localRow
  · exact Outside.frame_width p c (exterior_subframe shape frame)
  · exact localBank_width (fun r hr => (shape r hr).1.le) hg c localRow

private theorem banksWith_model (es : List Evidence) (p : Input) (a : Nat → Bool) :
    Models (banksWith es p) a ↔ (exterior es p.2).eval a = true ∧ (localProjection p).eval a = true := by
  rw [← JointPivot.pool_eval]
  constructor
  · rintro ⟨f,hf,model⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    rw [CNF.eval_append,Bool.and_eq_true] at model
    exact ⟨model.1,g,hg,model.2⟩
  · rintro ⟨frame,g,hg,localModel⟩
    exact ⟨_,List.mem_map_of_mem hg,by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨frame,localModel⟩⟩

theorem banksWith_equiv {p : Input} (shape : p.1.IsExactThreeDistinct) (a : Nat → Bool) :
    Models (banksWith (catalogue p.1) p) a ↔ Models (banks p) a := by
  rw [banksWith_model,exterior_eval shape,banks_model]

theorem check_same {p : Input} (shape : p.1.IsExactThreeDistinct) :
    exactCheck (banksWith (catalogue p.1) p) = exactCheck (banks p) := by
  apply Bool.eq_iff_iff.mpr
  rw [exactCheck_iff_majority (banksWith_size ..) (banksWith_width shape),
    exactCheck_iff_majority (banks_size p) (banks_width (fun r hr => (shape r hr).1.le))]
  unfold MajorityClosed
  simp only [banksWith_equiv shape]

private theorem implies_same {g h : CNF Nat} (thinG : ∀ r ∈ g, r.length ≤ 2)
    (thinH : ∀ r ∈ h, r.length ≤ 2) (same : ∀ a : Nat → Bool, g.eval a = h.eval a) (r : Clause Nat) :
    JointPivot.implies (g,[r]) = JointPivot.implies (h,[r]) := by
  apply Bool.eq_iff_iff.mpr
  simp only [JointPivot.implies_spec _ _ thinG,JointPivot.implies_spec _ _ thinH,same]

private theorem kept_same (p : Input) {g h : CNF Nat} (thinG : ∀ r ∈ g, r.length ≤ 2)
    (thinH : ∀ r ∈ h, r.length ≤ 2) (same : ∀ a : Nat → Bool, g.eval a = h.eval a) :
    kept p g = kept p h := by
  apply List.filter_congr
  intro r _
  rw [implies_same thinG thinH same r]

theorem finishBinary_available (f : CNF Nat) :
    (TwoTerminal.finishBinary f).isSome = true ↔ ∀ r ∈ f, r.length ≤ 2 := by
  change (if f.all (fun c => decide (c.length ≤ 2)) then some (TwoSAT.solve f) else none).isSome = true ↔ _
  split
  · next yes =>
    exact ⟨fun _ r hr => of_decide_eq_true (List.all_eq_true.mp yes r hr),fun _ => rfl⟩
  · next no =>
    constructor
    · intro bad
      cases bad
    · intro yes
      exact (no (List.all_eq_true.mpr fun r hr => decide_eq_true (yes r hr))).elim

private theorem finishBinary_available_of_frame (p : Input) {g : CNF Nat}
    (thin : ∀ r ∈ g, r.length ≤ 2) :
    (TwoTerminal.finishBinary (finish p g)).isSome = true ↔ ∀ r ∈ kept p g, r.length ≤ 2 := by
  rw [finishBinary_available]
  simp only [finish,List.mem_dedup,List.mem_append]
  exact ⟨fun all r hr => all r (Or.inr hr),fun all r hr => hr.elim (thin r) (all r)⟩

theorem finishBinary_same (p : Input) {g h : CNF Nat} (thinG : ∀ r ∈ g, r.length ≤ 2)
    (thinH : ∀ r ∈ h, r.length ≤ 2) (same : ∀ a : Nat → Bool, g.eval a = h.eval a) :
    TwoTerminal.finishBinary (finish p g) = TwoTerminal.finishBinary (finish p h) := by
  have sameAvailability := Bool.eq_iff_iff.mpr
    ((finishBinary_available_of_frame p thinG).trans
      ((kept_same p thinG thinH same) ▸ (finishBinary_available_of_frame p thinH).symm))
  have equalModel : (finish p g).Satisfiable ↔ (finish p h).Satisfiable :=
    exists_congr fun a => by rw [finish_exact thinG a,finish_exact thinH a,same]
  cases left : TwoTerminal.finishBinary (finish p g) <;>
    cases right : TwoTerminal.finishBinary (finish p h)
  · rfl
  · simp [left,right] at sameAvailability
  · simp [left,right] at sameAvailability
  · exact congrArg some (Bool.eq_iff_iff.mpr
      ((TwoTerminal.finishBinary_sound left).trans (equalModel.trans (TwoTerminal.finishBinary_sound right).symm)))

def decideWith (es : List Evidence) (p : Input) : Option Bool :=
  (summary (banksWith es p)).bind (fun g => TwoTerminal.finishBinary (finish p g))

theorem decideWith_same {p : Input} (shape : p.1.IsExactThreeDistinct) :
    decideWith (catalogue p.1) p = decideAt p := by
  have width : ∀ r ∈ p.1, r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have check : widthCheck p.1 = true := (widthCheck_exact _).mpr width
  have compare := check_same shape
  cases hcheck : exactCheck (banks p) with
  | false =>
    have no : exactCheck (banksWith (catalogue p.1) p) = false := compare.trans hcheck
    simp [decideWith,decideAt,tryProject,narrowPass,summary,check,hcheck,no]
  | true =>
    have yes : exactCheck (banksWith (catalogue p.1) p) = true := compare.trans hcheck
    have left : summary (banksWith (catalogue p.1) p) =
        some (compact (hull (banksWith (catalogue p.1) p))) := by simp [summary,yes]
    have right : summary (banks p) = some (compact (hull (banks p))) := by simp [summary,hcheck]
    obtain ⟨thinL,evalL,_⟩ := summary_exact (banksWith_size ..) (banksWith_width shape) left
    obtain ⟨thinR,evalR,_⟩ := summary_exact (banks_size p) (banks_width width) right
    have evalSame := fun a => Bool.eq_iff_iff.mpr ((evalL a).trans ((banksWith_equiv shape a).trans (evalR a).symm))
    simpa only [decideWith,decideAt,tryProject,narrowPass,check,ite_true,left,right,Option.bind_some,Option.map_some]
      using finishBinary_same p thinL thinR evalSame

def scanWith (f : CNF Nat) (es : List Evidence) : Option Bool :=
  (PairUniversalErase.pairs f).findSome? (fun ends => decideWith es (f,ends))

theorem scanWith_same {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    scanWith f (catalogue f) = scan f := by
  unfold scanWith scan
  have all : (fun ends => decideWith (catalogue f) (f,ends)) = (fun ends => decideAt (f,ends)) :=
    funext fun ends => decideWith_same (p := (f,ends)) shape
  rw [all]

def sharedSolve (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then
    (TwoTerminal.finishBinary f).orElse fun _ => scanWith f (catalogue f)
  else LearnedFrame.solve f

theorem sharedSolve_same (f : CNF Nat) : sharedSolve f = LearnedFrame.solve f := by
  unfold sharedSolve
  split
  · next fits =>
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp fits
    rw [scanWith_same shape,LearnedFrame.solve]
  · rfl

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryPairs
