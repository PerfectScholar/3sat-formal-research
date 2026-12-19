import ResidualColourPaletteBoundaryGateWitnessJointPrivate
import ResidualColourPaletteBoundaryGateWitnessSeparatorNative
import PvsNPNativeBridge

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle build_poly)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev Pins := encPair L (encPair L L)
private abbrev Z := encPair O (encPair C Pins)
abbrev ProblemCode := encPair C (encPair C Pins)
abbrev PairCode := encPair R R
abbrev EntryCode := encPair ProblemCode PairCode
private abbrev F := encPair C Z
private abbrev Opt := encOption B

theorem units_poly : ComputableInPolyTime units Pins C := by
  let x := fst L (encPair L L)
  let uv := snd L (encPair L L)
  let first := cons' x (const (encOut := R) [])
  let second := cons' uv.fst' (const (encOut := R) [])
  let third := cons' uv.snd' (const (encOut := R) [])
  exact cons' first (cons' second (cons' third (const (encOut := C) [])))

theorem frame_poly : ComputableInPolyTime frame ProblemCode F := by
  let base := fst C (encPair C Pins)
  let suffix := snd C (encPair C Pins)
  let pinned := listAppend' base (units_poly.comp suffix.snd')
  exact pinned.prod ((build_poly.comp base).prod suffix)

theorem unhit_poly : ComputableInPolyTime (fun q : Pivot × Clause Nat => unhit q.1 q.2)
    (encPair Pins R) B := by
  let uv := (fst Pins R).snd'
  let row := snd Pins R
  let left := contains row uv.fst'
  let right := contains row uv.snd'
  exact (bool_and' (bool_not.comp left) (bool_not.comp right)).of_enc_eq (fun _ => rfl)

theorem residual_poly : ComputableInPolyTime residual (encPair Z PairCode) C := by
  let ctx := encPair Z PairCode
  let env := fst ctx R
  let row := snd ctx R
  let check := unhit_poly.comp (env.fst'.snd'.snd'.prod row)
  let kept := filterWithInput (test := fun (q : Zone × RowPair) r => unhit q.1.2.2 r)
    (fst Z PairCode).snd'.fst' check
  let raw := encPair ctx R
  let perRow := fst raw L
  let prune := filterWithInput (test := fun (q : (Zone × RowPair) × Clause Nat) t => permitted q.1 t)
    (snd ctx R) (permitted_poly.comp (perRow.fst'.prod (snd raw L)))
  exact mapWithInput (f := fun (q : Zone × RowPair) r => r.filter (permitted q)) kept prune

theorem compiled_poly : ComputableInPolyTime compiled (encPair F PairCode) C := by
  let f := fst F PairCode
  let tail := residual_poly.comp (f.snd'.prod (snd F PairCode))
  exact listAppend' f.fst' tail

theorem checkPair_poly : ComputableInPolyTime checkPair (encPair F PairCode) Opt := by
  let f := fst F PairCode
  let tail := residual_poly.comp (f.snd'.prod (snd F PairCode))
  exact Exchange.binaryAnswer_poly.comp (f.fst'.prod tail)

theorem leftChoices_poly : ComputableInPolyTime leftChoices ProblemCode C := by
  let q := fst ProblemCode R
  let row := snd ProblemCode R
  let pass := privateCandidate_poly.comp (row.prod q.snd'.snd'.snd')
  exact filterWithInput (test := fun (q : Problem) r => privateCandidate r q.2.2.2.1 q.2.2.2.2)
    (snd C (encPair C Pins)).fst' pass

theorem rightChoices_poly : ComputableInPolyTime rightChoices ProblemCode C := by
  let q := fst ProblemCode R
  let row := snd ProblemCode R
  let order := q.snd'.snd'.snd'
  let pass := privateCandidate_poly.comp (row.prod (order.snd'.prod order.fst'))
  exact filterWithInput (test := fun (q : Problem) r => privateCandidate r q.2.2.2.2 q.2.2.2.1)
    (snd C (encPair C Pins)).fst' pass

theorem pairs_poly : ComputableInPolyTime pairs ProblemCode (encList PairCode) := by
  let boards := encPair C C
  let env := encPair boards R
  let input := leftChoices_poly.prod rightChoices_poly
  let entries := (fst boards R).snd'
  let pair := (fst env R).snd'.prod (snd env R)
  let right := mapWithInput (f := fun (p : (CNF Nat × CNF Nat) × Clause Nat) r => (p.2,r)) entries pair
  let allPairs := flatMapWithInput (f := fun (p : CNF Nat × CNF Nat) l => p.2.map (fun r => (l,r)))
    (fst C C) right
  exact allPairs.comp input

theorem answer_poly : ComputableInPolyTime answer ProblemCode Opt := by
  let s := snd C (encPair C Pins)
  let uv := s.snd'.snd'
  let env := encPair ProblemCode F
  let problem := fst env PairCode
  let read := checkPair_poly.comp (problem.snd'.prod (snd env PairCode))
  let options := mapWithInput (f := fun (p : Problem × Frame) r => checkPair (p.2,r))
    (pairs_poly.comp (fst ProblemCode F)) read
  let decision := WitnessSeparator.join_answers_poly.comp (options.comp (id'.prod frame_poly))
  exact (beq uv.fst' uv.snd').ite (const (some false)) decision

def eligible (q : Problem × RowPair) : Bool :=
  (q.1.2.1.contains q.2.1 && q.1.2.1.contains q.2.2) &&
  (privateCandidate q.2.1 q.1.2.2.2.1 q.1.2.2.2.2 &&
    privateCandidate q.2.2 q.1.2.2.2.2 q.1.2.2.2.1)

def widthTest (k : Nat) (rows : CNF Nat) : Bool :=
  rows.all fun r => Decidable.decide (r.length ≤ k)

def valid (q : Problem × RowPair) : Bool :=
  widthTest 2 q.1.1 && widthTest 3 q.1.2.1 && eligible q

theorem eligible_exact {q : Problem × RowPair} : eligible q = true ↔ q.2 ∈ pairs q.1 := by
  rw [pairs_exact]
  simp only [eligible,Bool.and_eq_true,List.contains_iff_mem]
  tauto

theorem valid_exact {q : Problem × RowPair} :
    valid q = true ↔ Binary q.1.1 ∧ (∀ r ∈ q.1.2.1,r.length ≤ 3) ∧ q.2 ∈ pairs q.1 := by
  unfold Binary
  simp only [valid,widthTest,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,eligible_exact]
  tauto

theorem widthTest_poly (k : Nat) : ComputableInPolyTime (widthTest k) C B := by
  let test := unary_le' (length_list L) (const k)
  exact allWithInput (test := fun (_ : CNF Nat) r => Decidable.decide (r.length ≤ k))
    id' (test.comp (snd C R))

theorem eligible_poly : ComputableInPolyTime eligible EntryCode B := by
  let q := fst ProblemCode PairCode
  let rs := q.snd'.fst'
  let uv := q.snd'.snd'.snd'
  let p := snd ProblemCode PairCode
  let l := contains rs p.fst'
  let r := contains rs p.snd'
  let left := privateCandidate_poly.comp (p.fst'.prod uv)
  let right := privateCandidate_poly.comp (p.snd'.prod (uv.snd'.prod uv.fst'))
  exact (bool_and' (bool_and' l r) (bool_and' left right)).of_enc_eq (fun _ => rfl)

theorem valid_poly : ComputableInPolyTime valid EntryCode B := by
  let q := fst ProblemCode PairCode
  exact bool_and' (bool_and' ((widthTest_poly 2).comp q.fst') ((widthTest_poly 3).comp q.snd'.fst'))
    eligible_poly

def Language : Set (Problem × RowPair) := {q | valid q = true ∧ Fixed q.1 q.2}

theorem compiled_width {q : Problem × RowPair} (good : valid q = true) :
    ∀ r ∈ compiled (frame q.1,q.2),r.length ≤ 3 := by
  obtain ⟨base,tail,_⟩ := valid_exact.mp good
  intro r hr
  rcases List.mem_append.mp hr with prefix_ | last
  · rcases List.mem_append.mp prefix_ with first | pinned
    · exact (base _ first).trans (by decide)
    · simp only [units,List.mem_cons,List.mem_nil_iff,or_false] at pinned
      rcases pinned with rfl | rfl | rfl <;> exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
  · exact width_residual tail _ last

theorem language_upper : PolyTimeReducible EntryCode C Language ThreeSAT := by
  refine ⟨fun q => if valid q then compiled (frame q.1,q.2) else [[]],?_,?_⟩
  · let p := fst ProblemCode PairCode
    let emitted := (frame_poly.comp p).prod (snd ProblemCode PairCode)
    exact valid_poly.ite (compiled_poly.comp emitted) (const [[]])
  · intro q
    change (valid q = true ∧ Fixed q.1 q.2) ↔ _
    cases h : valid q with
    | false => simp [h,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
    | true =>
      obtain ⟨thin,_,pair⟩ := valid_exact.mp h
      obtain ⟨hl,hr,left,right⟩ := pairs_exact.mp pair
      have solved := compiled_exact thin (x := q.1.2.2.1) hl hr left right
      have width := compiled_width h
      simp only [h,ite_true,true_and,ThreeSAT,Set.mem_setOf_eq]
      exact ⟨fun good => ⟨width,solved.mpr good⟩,fun hit => solved.mp hit.2⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint
