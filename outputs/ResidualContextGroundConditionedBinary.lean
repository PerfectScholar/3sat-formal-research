import ResidualSharedAffineDenialReplay
import ResidualContextGroundSharedPruningAffineExact

/-! Project conditioned affine systems to exact binary consequences without requiring binary definability. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (Satisfiable)
open SharedAffineDenialReplay (Book Cut survives)

set_option maxHeartbeats 1000000
attribute [local irreducible] SharedAffineDenialReplay.build SharedAffineDenialReplay.condition
  SharedAffineDenialReplay.survives ContextGround.ambient AffineBinaryAbsorption.solveBinary
  Prune.attempt Prune.solveCNF Raw.decode

def zeroLabel (v : Nat) : AffineEquation Nat := ⟨[v,v],false⟩

def core (s : Mixed) : XORSAT.System :=
  ContextGround.ambient s ++ s.2.distinctVars.map zeroLabel

abbrev Env := Book × (CNF Nat × CNF Nat)

def setup (s : Mixed) : Env :=
  let frame := Relaxation.binaryFrame s
  (SharedAffineDenialReplay.build (core s),frame,BinaryCoreSummary.catalog frame.distinctVars)

def summary (b : Book) (t : Cut) (cs : CNF Nat) : CNF Nat :=
  cs.filter fun c => !survives b t c

def query (p : Env) (r : Clause Nat) : CNF Nat :=
  let t := SharedAffineDenialReplay.condition p.1 r
  p.2.1 ++ summary p.1 t p.2.2

def refuted (p : Env) (r : Clause Nat) : Bool := !TwoSAT.solve (query p r)

private theorem binary_frame_width (s : Mixed) : ∀ c ∈ Relaxation.binaryFrame s,c.length ≤ 2 :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

private theorem ordinary_names (s : Mixed) {c : Clause Nat} (used : c ∈ s.2) :
    SharedAffineDenialReplay.Covers (core s) c := by
  intro l inRow
  have inNames : l.1 ∈ s.2.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,used,l.2,inRow⟩)
  exact XORSAT.mem_labels.mpr ⟨zeroLabel l.1,List.mem_append_right _ (List.mem_map_of_mem inNames),by simp [zeroLabel]⟩

private theorem catalog_names (s : Mixed) {c : Clause Nat} (used : c ∈ (setup s).2.2) :
    SharedAffineDenialReplay.Covers (core s) c := by
  intro l inRow
  have inScope := ((BinaryCoreSummary.catalog_spec _ _).mp used).2 l inRow
  obtain ⟨d,inFrame,sign,inVars⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp inScope)
  have inOrig : d ∈ s.2 := (List.mem_filter.mp inFrame).1
  exact ordinary_names s inOrig (l.1,sign) inVars

theorem core_model (s : Mixed) {a : Nat → Bool} (board : s.1.Holds a)
    (frame : (Relaxation.binaryFrame s).eval a = true) : (core s).Holds a := by
  apply (AffineRelativeBasis.holds_append ..).mpr
  constructor
  · rw [ContextGround.ambient]
    change (s.1 ++ AffineFrameConsequences.hull (Relaxation.binaryFrame s)).Holds a
    exact (AffineRelativeBasis.holds_append ..).mpr
      ⟨board,AffineFrameConsequences.hull_holds (binary_frame_width s) frame⟩
  · intro e used
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    change a v + (a v + 0) = false
    rw [add_zero,BooleanRing.add_self]
    rfl

theorem summary_exact (s : Mixed) {r : Clause Nat} (used : r ∈ s.2) (c : Clause Nat) :
    c ∈ summary (setup s).1 (SharedAffineDenialReplay.condition (setup s).1 r) (setup s).2.2 ↔
      c ∈ (setup s).2.2 ∧ ∀ a, (core s).Holds a → r.eval a = false → c.eval a = true := by
  simp only [summary,List.mem_filter]
  apply and_congr_right
  intro listed
  have exact' := SharedAffineDenialReplay.survives_exact (core s) (ordinary_names s used) (catalog_names s listed)
  change (!survives (SharedAffineDenialReplay.build (core s))
    (SharedAffineDenialReplay.condition (SharedAffineDenialReplay.build (core s)) r) c) = true ↔ _
  constructor
  · intro absent a model denial
    rw [Bool.not_eq_true'] at absent
    exact Bool.eq_true_of_not_eq_false fun h => Bool.false_ne_true
      (absent.symm.trans (exact'.mpr ⟨a,model,denial,h⟩))
  · intro follows
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    rintro answer
    obtain ⟨a,model,denial,bad⟩ := exact'.mp answer
    exact Bool.false_ne_true (bad.symm.trans (follows a model denial))

theorem query_binary (s : Mixed) (r : Clause Nat) : ∀ c ∈ query (setup s) r,c.length ≤ 2 := by
  intro c used
  rcases List.mem_append.mp used with old | new
  · exact binary_frame_width s c old
  · exact ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp new).1).1

theorem refuted_sound (s : Mixed) {r : Clause Nat} (used : r ∈ s.2)
    (hit : refuted (setup s) r = true) {a : Nat → Bool} (board : s.1.Holds a)
    (frame : (Relaxation.binaryFrame s).eval a = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro denial
  have shared := core_model s board frame
  have compatible : (query (setup s) r).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc => by
    rcases List.mem_append.mp hc with old | new
    · exact (CNF.eval_eq_true_iff ..).mp frame _ old
    · exact ((summary_exact s used c).mp new).2 a shared denial
  have live := (TwoSAT.solve_eq_true_iff _).mpr ⟨query_binary s r,⟨a,compatible⟩⟩
  simp [refuted,live] at hit

def drop (p : Env) (r : Clause Nat) : Bool := Prune.ternary r && refuted p r

def prune (s : Mixed) : Mixed :=
  let p := setup s
  (s.1,s.2.filter fun r => !drop p r)

theorem frame_stays (s : Mixed) : Relaxation.binaryFrame (prune s) = Relaxation.binaryFrame s := by
  change (s.2.filter _).filter AffineBinaryAbsorption.binary = s.2.filter AffineBinaryAbsorption.binary
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  cases short : AffineBinaryAbsorption.binary r
  · simp
  · have length : r.length ≤ 2 := of_decide_eq_true short
    have notThree : Prune.ternary r = false := by
      unfold Prune.ternary
      simp only [decide_eq_false_iff_not]
      omega
    simp [drop,notThree]

theorem prune_exact (s : Mixed) (a : Nat → Bool) :
    Feedback.Units.Model (prune s) a ↔ Feedback.Units.Model s a := by
  constructor
  · intro reduced
    have frame := Relaxation.binary_frame_keeps reduced
    rw [frame_stays] at frame
    refine ⟨reduced.1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases removed : drop (setup s) r
    · exact (CNF.eval_eq_true_iff ..).mp reduced.2 r (List.mem_filter.mpr ⟨used,by simp [removed]⟩)
    · exact refuted_sound s used (Bool.and_eq_true_iff.mp removed).2 reduced.1 frame
  · intro model
    exact ⟨model.1,(CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp used).1⟩

theorem prune_sat (s : Mixed) : Satisfiable (prune s) ↔ Satisfiable s :=
  exists_congr (prune_exact s)

def finish (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (AffineBinaryAbsorption.solveBinary s).orElse fun _ => Prune.attempt rank cap held width s

theorem finish_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : finish rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  rw [finish] at hit
  cases direct : AffineBinaryAbsorption.solveBinary s with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact Prune.attempt_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact AffineBinaryAbsorption.solveBinary_exact direct

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  finish rank cap held width (prune s)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (finish_exact hit).trans (prune_sat s)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width (Raw.decode f)).orElse fun _ => Prune.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact Prune.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : Prune.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (Prune.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned
