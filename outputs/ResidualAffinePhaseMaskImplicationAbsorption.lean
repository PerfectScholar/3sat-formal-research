import ResidualAffinePhaseMaskPairClosure
import ResidualScopeGuardImplicationTable

/-! Absorb binary clauses into an affine board using a shared implication table. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope
open SharedXORFactors

abbrev Oracle := GuardImplicationTable.Oracle
abbrev Marks := List (Row × Option Eqn)

def frame (q : Query) : CNF Nat :=
  CanonicalResidual.ProjectionWidth.BinaryAffine.binaryCore q.2 ++
    AffineWidthTwo.asCNF (AffineWidthTwo.consequences q.1)

theorem frame_width (q : Query) : ∀ r ∈ frame q, r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with original | affine
  · exact CanonicalResidual.ProjectionWidth.BinaryAffine.binaryCore_width q.2 r original
  · exact AffineWidthTwo.asCNF_width _ r affine

theorem frame_sound {q : Query} {a : Assignment} (model : AffineUnitPropagation.Holds q a) :
    (frame q).eval a = true := by
  refine (CNF.eval_eq_true_iff ..).mpr fun r seen => ?_
  rcases List.mem_append.mp seen with original | affine
  · exact (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp original).1
  · have yes := (AffineWidthTwo.asCNF_exact (AffineWidthTwo.consequences_narrow q.1) a).mpr
      (AffineWidthTwo.consequences_sound model.1)
    exact (CNF.eval_eq_true_iff ..).mp yes r affine

def markTwo (o : Oracle) (l r : Literal Nat) : Option Eqn :=
  if GuardImplicationTable.precedes o l.negate l then some (AffineClauseLearning.pin l)
  else if GuardImplicationTable.precedes o r.negate r then some (AffineClauseLearning.pin r)
  else if GuardImplicationTable.precedes o r l.negate then some (AffineUnion.link (l.negate,r))
  else none

def mark (o : Oracle) : Row → Option Eqn
  | [] => some ⟨[],true⟩
  | [l] => some (AffineClauseLearning.pin l)
  | [l,r] => markTwo o l r
  | _ => none

private theorem link_eval (l r : Literal Nat) (a : Assignment) :
    (AffineUnion.link (l.negate,r)).Holds a ↔ (Literal.eval a l.negate = true ↔ r.eval a = true) := by
  simpa only [Literal.eval_eq_true_iff] using AffineUnion.link_exact l.negate r a

private theorem pin_of_precedes {f : CNF Nat} {l : Literal Nat} {a : Assignment}
    (forced : GuardAnchorOrder.Precedes f l.negate l) (model : f.eval a = true) : l.eval a = true := by
  cases state : l.eval a
  · have yes := forced a model (by simp [state])
    rwa [state] at yes
  · rfl

/-- The emitted equation alone implies the source clause, with no background assumption. -/
theorem mark_covers {o : Oracle} {r : Row} {e : Eqn} (hit : mark o r = some e)
    {a : Assignment} (holds : e.Holds a) : r.eval a = true := by
  rcases r with _ | ⟨l,_ | ⟨r,_ | ⟨_,_⟩⟩⟩
  · cases hit
    simp [AffineEquation.Holds] at holds
  · cases hit
    simp [Clause.eval_cons,Clause.eval_nil,(AffineClauseLearning.pin_exact l a).mp holds]
  · change markTwo o l r = some e at hit
    unfold markTwo at hit
    split at hit
    · cases hit
      simp [Clause.eval_cons,(AffineClauseLearning.pin_exact l a).mp holds]
    · split at hit
      · cases hit
        simp [Clause.eval_cons,(AffineClauseLearning.pin_exact r a).mp holds]
      · split at hit
        · cases hit
          have same := (link_eval l r a).mp holds
          cases value : l.eval a
          · have yes := same.mp (by simp [value])
            simp [Clause.eval_cons,value,yes]
          · simp [Clause.eval_cons,value]
        · cases hit
  · cases hit

/-- On models of the shared table's formula, a marked clause implies its equation. -/
theorem mark_sound {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {r : Row} {e : Eqn} (hit : mark (GuardImplicationTable.build f) r = some e)
    {a : Assignment} (base : f.eval a = true) (source : r.eval a = true) : e.Holds a := by
  rcases r with _ | ⟨l,_ | ⟨r,_ | ⟨_,_⟩⟩⟩
  · simp [Clause.eval_nil] at source
  · cases hit
    exact (AffineClauseLearning.pin_exact l a).mpr (by simpa [Clause.eval_cons] using source)
  · change markTwo (GuardImplicationTable.build f) l r = some e at hit
    unfold markTwo at hit
    split at hit
    · rename_i found
      cases hit
      exact (AffineClauseLearning.pin_exact l a).mpr
        (pin_of_precedes ((GuardImplicationTable.precedes_exact width _ _).mp found) base)
    · split at hit
      · rename_i found
        cases hit
        exact (AffineClauseLearning.pin_exact r a).mpr
          (pin_of_precedes ((GuardImplicationTable.precedes_exact width _ _).mp found) base)
      · split at hit
        · rename_i found
          cases hit
          refine (link_eval l r a).mpr ⟨?_,(GuardImplicationTable.precedes_exact width _ _).mp found a base⟩
          intro denied
          cases value : l.eval a
          · simpa [Clause.eval_cons,value] using source
          · simp [value] at denied
        · cases hit
  · cases hit

def tag (p : Oracle × CNF Nat) : Marks := p.2.map fun r => (r,mark p.1 r)

def convert (p : Oracle × CNF Nat) : Query :=
  let ts := tag p
  (RankOneClosure.extracted ts,RankOneClosure.pending ts)

theorem convert_equation {o : Oracle} {f : CNF Nat} {e : Eqn} :
    e ∈ (convert (o,f)).1 ↔ ∃ r ∈ f, mark o r = some e := by
  simp only [convert,RankOneClosure.extracted,tag,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    cases result : mark o r with
    | none => simp [result] at he
    | some v =>
      have same : e = v := by simpa [result] using he
      exact ⟨r,hr,result.trans (congrArg some same.symm)⟩
  · rintro ⟨r,hr,h⟩
    exact ⟨_,List.mem_map_of_mem hr,by simp [h]⟩

theorem convert_clause {o : Oracle} {f : CNF Nat} {r : Row} :
    r ∈ (convert (o,f)).2 ↔ r ∈ f ∧ mark o r = none := by
  simp [convert,RankOneClosure.pending,tag,List.filter_map]

theorem convert_exact {base f : CNF Nat} (width : ∀ r ∈ base, r.length ≤ 2) (a : Assignment)
    (usingBase : f.eval a = true → base.eval a = true) :
    AffineUnitPropagation.Holds (convert (GuardImplicationTable.build base,f)) a ↔ f.eval a = true := by
  constructor
  · rintro ⟨known,ordinary⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases h : mark (GuardImplicationTable.build base) r with
    | none => exact (CNF.eval_eq_true_iff ..).mp ordinary r (convert_clause.mpr ⟨hr,h⟩)
    | some e => exact mark_covers h (known e (convert_equation.mpr ⟨r,hr,h⟩))
  · intro model
    refine ⟨fun e he => ?_,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (convert_clause.mp hr).1)⟩
    obtain ⟨r,hr,found⟩ := convert_equation.mp he
    exact mark_sound width found (usingBase model) ((CNF.eval_eq_true_iff ..).mp model r hr)

def compress (q : Query) : Query :=
  let body := convert (GuardImplicationTable.build (frame q),q.2)
  (body.1 ++ q.1,body.2)

theorem compress_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (compress q) a ↔ AffineUnitPropagation.Holds q a := by
  let candidate := convert (GuardImplicationTable.build (frame q),q.2)
  change ((candidate.1 ++ q.1).Holds a ∧ candidate.2.eval a = true) ↔ (q.1.Holds a ∧ q.2.eval a = true)
  rw [holds_append]
  constructor
  · rintro ⟨⟨equations,old⟩,ordinary⟩
    exact ⟨old,(convert_exact (frame_width q) a (fun h => frame_sound ⟨old,h⟩)).mp ⟨equations,ordinary⟩⟩
  · rintro ⟨old,ordinary⟩
    obtain ⟨new,remains⟩ := (convert_exact (frame_width q) a (fun h => frame_sound ⟨old,h⟩)).mpr ordinary
    exact ⟨⟨new,old⟩,remains⟩

def solve (q : Query) : Option Bool :=
  (PairHalf.Saturation.solve (compress q)).orElse (fun _ => PairHalf.Saturation.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases chosen : PairHalf.Saturation.solve (compress q) with
  | none => exact PairHalf.Saturation.solve_exact (by simpa [solve,chosen] using hit)
  | some answer =>
    have result : answer = b := by simpa [solve,chosen] using hit
    subst b
    exact (PairHalf.Saturation.solve_exact chosen).trans (exists_congr (compress_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : PairHalf.Saturation.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases candidate : PairHalf.Saturation.solve (compress q) <;> simp [candidate,prior] at found
  | some answer =>
    have same : answer = true ↔ b = true := (solve_exact found).trans (PairHalf.Saturation.solve_exact prior).symm
    cases answer <;> cases b <;> simp_all

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

theorem tryMask_retains {p : Probe} {b : Bool} (prior : PairHalf.Saturation.tryMask p = some b) : tryMask p = some b :=
  solve_retains prior

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i verified
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp verified)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption
