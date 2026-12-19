import ResidualBinaryCoverProfile
import ResidualSilentPivotCompactNative
import ResidualSeedDomainImplicationCoverNative
import ResidualContextualBinaryNative

namespace CanonicalResidual.BinaryCoverProfile

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
  (falsifiable falsifiable_poly)

set_option maxHeartbeats 1100000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev O := GuardImplicationTable.encOracle
private abbrev Y := encPair C C
private abbrev P := encPair C N
private abbrev E := encPair O Y

private theorem blocks_poly : ComputableInPolyTime (fun p : Oracle × (Lit × Lit) => blocks p.1 p.2.1 p.2.2)
    (encPair O (encPair L L)) B := by
  let pair := snd O (encPair L L)
  have negate : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact GuardImplicationTable.precedes_poly.comp
    ((fst O (encPair L L)).prod ((negate.comp pair.fst').prod pair.snd'))

private theorem pending_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => pending p.1 p.2) (encPair O C) C := by
  let input := fst (encPair O C) R
  exact filterWithInput (test := fun (p : Oracle × CNF Nat) r => falsifiable p.1 r) (snd O C)
    (falsifiable_poly.comp (input.fst'.prod (snd (encPair O C) R)))

private abbrev K := encPair O (encPair R R)

private theorem neighbors_poly :
    ComputableInPolyTime (fun p : Oracle × (Row × Row) => neighbors p.1 p.2.1 p.2.2) K R := by
  let outer := fst K L
  let inner := fst (encPair K L) L
  have lookup : ComputableInPolyTime (fun p : (Oracle × (Row × Row)) × Lit =>
      p.1.2.2.any (fun x => blocks p.1.1 x p.2)) (encPair K L) B :=
    anyWithInput (test := fun (p : (Oracle × (Row × Row)) × Lit) x => blocks p.1.1 x p.2)
      outer.snd'.snd' (blocks_poly.comp (inner.fst'.fst'.prod ((snd (encPair K L) L).prod inner.snd')))
  exact filterWithInput (test := fun (p : Oracle × (Row × Row)) y =>
    p.2.2.any (fun x => blocks p.1 x y)) (snd O (encPair R R)).fst' lookup

theorem demands_poly : ComputableInPolyTime (fun p : Oracle × Banks => demands p.1 p.2.1 p.2.2) E C := by
  let outer := fst E R
  have label : ComputableInPolyTime (fun p : Oracle × Banks => p.2.2.flatten.dedup) E R :=
    (AutarkyProfile.dedup_poly L).comp ((flatten L).comp (snd O Y).snd')
  have work : ComputableInPolyTime
      (fun p : (Oracle × Banks) × Row => neighbors p.1.1 p.1.2.2.flatten.dedup p.2) (encPair E R) R :=
    neighbors_poly.comp (outer.fst'.prod ((label.comp outer).prod (snd E R)))
  exact AutarkyProfile.uniqueRows_poly.comp
    (mapWithInput (f := fun (p : Oracle × Banks) r => neighbors p.1 p.2.2.flatten.dedup r) (snd O Y).fst' work)

theorem scanDemands_poly : ComputableInPolyTime scanDemands Y B := by
  let input := fst Y R
  let pack := input.fst'.prod (snd Y R)
  have scan : ComputableInPolyTime (fun p : Banks => p.2.all (SilentPivot.Compact.accepts p.1)) Y B :=
    allWithInput (test := fun (p : Banks) r => SilentPivot.Compact.accepts p.1 r) (snd C C)
      (SilentPivot.Compact.accepts_poly.comp pack)
  have plain : ComputableInPolyTime (fun p : Banks => p.2.all (SilentPivot.Compact.covers p.1)) Y B :=
    allWithInput (test := fun (p : Banks) r => SilentPivot.Compact.covers p.1 r) (snd C C)
      (SilentPivot.Compact.covers_poly.comp pack)
  have gate : ComputableInPolyTime SilentPivot.Compact.bounded C B := computableInPolyTime_all_length_le 2
  let profile := (SilentPivot.Compact.compile_poly.comp (fst C C)).prod (snd C C)
  exact (gate.comp (fst C C)).ite (scan.comp profile) plain

theorem testPending_poly : ComputableInPolyTime (fun p : Oracle × Banks => testPending p.1 p.2.1 p.2.2) E B :=
  scanDemands_poly.comp (demands_poly.prod (snd O Y).snd')

attribute [local irreducible] GuardImplicationTable.build testPending pending ComputableInPolyTime in
theorem check_poly : ComputableInPolyTime (fun p : CNF Nat × Banks => check p.1 p.2) (encPair C Y) B := by
  let base := fst C Y
  let arms := snd C Y
  have table : ComputableInPolyTime (fun p : CNF Nat × Banks => GuardImplicationTable.build p.1)
      (encPair C Y) O := GuardImplicationTable.build_poly.comp base
  let data := fst O Y
  let rest := snd O Y
  have pair : ComputableInPolyTime (fun p : Oracle × Banks => (p.1,(pending p.1 p.2.1,pending p.1 p.2.2))) E E :=
    data.prod ((pending_poly.comp (data.prod rest.fst')).prod (pending_poly.comp (data.prod rest.snd')))
  exact (testPending_poly.comp (pair.comp (table.prod arms))).of_enc_eq (fun _ => rfl)

def banks (p : Banks) : List (CNF Nat) := [p.1,p.2]

def summarize (p : Banks) : Option (CNF Nat) :=
  if SemanticJointPivot.allBinary (banks p) then
    if check (JointPhaseHull.units (banks p)) p then some (JointPhaseHull.units (banks p))
    else if check (JointPhaseHull.hull (banks p)) p then some (JointPhaseHull.hull (banks p))
    else none
  else none

theorem summarize_eq (p : Banks) : summarize p = JointPhaseHull.checked (banks p) := by
  unfold summarize JointPhaseHull.checked
  by_cases gate : SemanticJointPivot.allBinary (banks p) = true
  · have thin : ∀ r ∈ p.2,r.length ≤ 2 := fun r used =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp gate p.2 (by simp [banks])) r used)
    simp only [gate,ite_true]
    rw [same_as_phase_cover (fun r used => JointPhaseHull.hull_binary r
      ((JointPhaseHull.units_sublist _).subset used)) thin,same_as_phase_cover JointPhaseHull.hull_binary thin]
    rfl
  · simp [gate]

theorem summarize_poly : ComputableInPolyTime summarize Y (encOption C) := by
  have list : ComputableInPolyTime banks Y (encList C) :=
    cons' (fst C C) (cons' (snd C C) (const []))
  let unit := JointPhaseHull.units_poly.comp list
  let hull := JointPhaseHull.hull_poly.comp list
  let fit := SemanticJointPivot.allBinary_poly.comp list
  let unitCheck := check_poly.comp (unit.prod id')
  let hullCheck := check_poly.comp (hull.prod id')
  let none : ComputableInPolyTime (fun _ : Banks => (Option.none : Option (CNF Nat))) Y (encOption C) :=
    const Option.none
  exact fit.ite (unitCheck.ite ((optionSome C).comp unit)
    (hullCheck.ite ((optionSome C).comp hull) none)) none

def summary (p : BoundedPivot.Input) : Option (CNF Nat) :=
  summarize (ContextualBinaryPivot.withFrame p false,ContextualBinaryPivot.withFrame p true)

theorem summary_eq (p : BoundedPivot.Input) : summary p = ContextualBinaryPivot.summary p :=
  summarize_eq _

theorem summary_poly : ComputableInPolyTime summary P (encOption C) :=
  summarize_poly.comp ((ContextualBinaryPivot.withFrame_poly false).prod (ContextualBinaryPivot.withFrame_poly true))

def project (p : BoundedPivot.Input) : CNF Nat := (summary p).elim p.1 (ContextualBinaryPivot.output p)

theorem project_poly : ComputableInPolyTime project P C :=
  optionElimWithInput (body := ContextualBinaryPivot.output) summary_poly (fst C N)
    (listAppend' (ContextualBinaryPivot.remaining_poly.comp (fst P C)) (snd P C))

def pick (f : CNF Nat) : Option Nat := f.distinctVars.find? fun v => (summary (f,v)).isSome

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => project (f,v))

theorem step_eq : step = ContextualBinaryPivot.step := by
  funext f
  simp [step,pick,project,ContextualBinaryPivot.step,ContextualBinaryPivot.pick,
    ContextualBinaryPivot.applyPivot,summary_eq]

theorem step_poly : ComputableInPolyTime step C C := by
  have choose : ComputableInPolyTime pick C (encOption N) :=
    findWithInput (test := fun f v => (summary (f,v)).isSome)
      (CNF.computableInPolyTime_distinctVars N) (optionIsSome summary_poly)
  exact optionElimWithInput (body := fun f v => project (f,v)) choose id' project_poly

def close (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

theorem close_poly : ComputableInPolyTime close C C := ContextualBinaryPivot.iterateLike_poly step_eq step_poly

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  rw [close,step_eq,← ContextualBinaryPivot.close]
  exact ContextualBinaryPivot.close_sat f

def solve (f : CNF Nat) : Option Bool :=
  SignedPacket.decideNarrow (close (SilentPivot.Compact.prepare f))

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable :=
  (SignedPacket.decideNarrow_exact hit).trans ((close_sat _).trans (SilentPivot.Compact.prepare_sat f))

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  SignedPacket.decideNarrow_poly.comp (close_poly.comp
    (SilentPivot.Compact.closure_poly.comp SignedPacket.Closure.finish_poly))

theorem close_width_two {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) :
    ∀ r ∈ close f,r.length ≤ 2 := by
  intro r hr
  by_contra wide
  have retained : r ∈ (close f).filter (fun r => !ContextualBinaryPivot.short r) :=
    List.mem_filter.mpr ⟨hr,by simp [ContextualBinaryPivot.short,wide]⟩
  rw [close,step_eq] at retained
  have original := (ContextualBinaryPivot.rounds_shape f _).2.1.subset retained
  exact wide (width r (List.mem_filter.mp original).1)

theorem extends_compact {f : CNF Nat} {b : Bool} (old : SilentPivot.Compact.solve f = some b) :
    solve f = some b := by
  have width := close_width_two (SignedPacket.decideNarrow_width old)
  have ready := (CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ClauseMinimum.narrow_exact _).mpr width
  have new : solve f = some (TwoSAT.solve (close (SilentPivot.Compact.prepare f))) := by
    simp [solve,SignedPacket.decideNarrow,ready]
  have same := (solve_exact new).trans (SilentPivot.Compact.solve_exact old).symm
  exact new.trans (congrArg some (Bool.eq_iff_iff.mpr same))

def solvePinned : CNF Nat × Row → Option Bool := LinearTwoPinMinimum.AnchoredChain.afterUnit solve

theorem solvePinned_exact {f : CNF Nat} {ps : Row} {b : Bool} (hit : solvePinned (f,ps) = some b) :
    b = true ↔ (f.restrictList ps).Satisfiable :=
  LinearTwoPinMinimum.AnchoredChain.afterUnit_exact (fun h => solve_exact h) hit

theorem solvePinned_poly : ComputableInPolyTime solvePinned (encPair C R) (encOption B) :=
  LinearTwoPinMinimum.AnchoredChain.afterUnit_poly solve_poly

end CanonicalResidual.BinaryCoverProfile
