import ResidualContextGroundPairDenialNative

/-! Iterate exact pair denials over a fixed quadratic catalogue. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope

set_option maxHeartbeats 1100000
attribute [local irreducible] Feedback.prepare Feedback.refutes Feedback.attempt PairDenial.learned
  PairDenial.solveCNF Raw.decode

def square (r : Clause Nat) : Bool := Decidable.decide (r.length = 2)

def pool (s : Mixed) : CNF Nat :=
  (BinaryCoreSummary.catalog (Relaxation.binaryFrame s).distinctVars).filter square

abbrev Plan := CNF Nat × (Mixed × Clause Nat)

def plan (s : Mixed) (r : Clause Nat) : Plan := (pool s,s,r)

def augment (s : Mixed) (known : CNF Nat) : Mixed := (s.1,s.2 ++ known)

def additions (s : Mixed) (r : Clause Nat) (known : CNF Nat) : CNF Nat :=
  PairDenial.learned (Feedback.prepare (augment s known)) r

def tick (p : Plan) (known : CNF Nat) : CNF Nat :=
  let seen := additions p.2.1 p.2.2 known
  p.1.filter fun c => known.contains c || seen.contains c

def run (p : Plan) (n : Nat) : CNF Nat := (tick p)^[n] []

def close (p : Plan) : CNF Nat := run p p.1.length

def refutesWith (cs : CNF Nat) (s : Mixed) (r : Clause Nat) : Bool :=
  let ext := augment s (close (cs,s,r))
  Feedback.refutes (Feedback.prepare ext) r

theorem pool_iff (s : Mixed) (r : Clause Nat) :
    r ∈ pool s ↔ r.length = 2 ∧ ∀ l ∈ r,l.1 ∈ (Relaxation.binaryFrame s).vars := by
  simp only [pool,List.mem_filter,BinaryCoreSummary.catalog_spec,square,decide_eq_true_eq,CNF.mem_distinctVars]
  exact ⟨fun ⟨⟨_,scope⟩,len⟩ => ⟨len,scope⟩,fun ⟨len,scope⟩ => ⟨⟨len.le,scope⟩,len⟩⟩

theorem pool_size (s : Mixed) :
    let n := (Relaxation.binaryFrame s).distinctVars.length
    (pool s).length ≤ 1 + 2*n + 4*n^2 := by
  dsimp
  rw [← BinaryCoreSummary.catalog_length (Relaxation.binaryFrame s).distinctVars]
  exact List.length_filter_le _ _

theorem tick_sublist (p : Plan) (known : CNF Nat) : (tick p known).Sublist p.1 :=
  List.filter_sublist

theorem run_sublist (p : Plan) (n : Nat) : (run p n).Sublist p.1 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    rw [run,Function.iterate_succ_apply']
    exact tick_sublist _ _

theorem tick_carries {p : Plan} {known : CNF Nat} (sub : known.Sublist p.1) :
    known.Sublist (tick p known) := by
  apply List.sublist_filter_iff.mpr
  exact ⟨known,sub,(List.filter_eq_self.mpr fun _ used =>
    Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))).symm⟩

theorem run_grows (p : Plan) {n m : Nat} (le : n ≤ m) : (run p n).Sublist (run p m) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step j _ prev =>
    apply prev.trans
    change (run p j).Sublist ((tick p)^[j+1] [])
    rw [Function.iterate_succ_apply']
    exact tick_carries (run_sublist p j)

private theorem done_after (p : Plan) (n : Nat) (known : CNF Nat) (sub : known.Sublist p.1)
    (bound : p.1.length ≤ known.length + n) : tick p ((tick p)^[n] known) = (tick p)^[n] known := by
  induction n generalizing known with
  | zero =>
    change tick p known = known
    have small := (tick_sublist p known).length_le
    exact ((tick_carries sub).eq_of_length_le (by omega)).symm
  | succ n ih =>
    by_cases same : tick p known = known
    · rwa [Function.iterate_fixed same]
    · have more : known.length < (tick p known).length :=
        Nat.lt_of_not_ge fun h => same ((tick_carries sub).eq_of_length_le h).symm
      rw [Function.iterate_succ_apply]
      exact ih _ (tick_sublist _ _) (by omega)

theorem close_fixed (p : Plan) : tick p (close p) = close p :=
  done_after p p.1.length [] (List.nil_sublist _) (by simp)

theorem augmented_frame (s : Mixed) {known : CNF Nat} (sub : known ⊆ pool s) :
    Relaxation.binaryFrame (augment s known) = Relaxation.binaryFrame s ++ known := by
  unfold Relaxation.binaryFrame
  change (s.2 ++ known).filter _ = s.2.filter _ ++ known
  rw [List.filter_append]
  apply congrArg (s.2.filter AffineBinaryAbsorption.binary ++ ·)
  apply List.filter_eq_self.mpr
  exact fun _ h => decide_eq_true ((pool_iff ..).mp (sub h)).1.le

theorem augmented_names (s : Mixed) {known : CNF Nat} (sub : known ⊆ pool s) {v : Nat} :
    v ∈ (Relaxation.binaryFrame (augment s known)).vars ↔ v ∈ (Relaxation.binaryFrame s).vars := by
  rw [augmented_frame s sub]
  constructor
  · intro used
    obtain ⟨row,inFrame,sign,lit⟩ := CNF.mem_vars.mp used
    rcases List.mem_append.mp inFrame with base | new
    · exact CNF.mem_vars.mpr ⟨row,base,sign,lit⟩
    · exact ((pool_iff s row).mp (sub new)).2 (v,sign) lit
  · intro base
    obtain ⟨row,inFrame,sign,lit⟩ := CNF.mem_vars.mp base
    exact CNF.mem_vars.mpr ⟨row,List.mem_append_left _ inFrame,sign,lit⟩

theorem additions_inside (s : Mixed) (r : Clause Nat) {known : CNF Nat} (sub : known ⊆ pool s) :
    additions s r known ⊆ pool s := by
  intro c new
  obtain ⟨l,hl,m,hm,_,rfl⟩ := PairDenial.learned_exact.mp new
  let ext := augment s known
  have base (l : Literal Nat) (used : l ∈ (Feedback.prepare ext).2.1) :
      l.1 ∈ (Relaxation.binaryFrame s).vars := by
    rw [Feedback.prepare] at used
    exact (augmented_names s sub).mp ((GuardImplicationTable.vertices_mem _ _).mp used)
  refine (pool_iff ..).mpr ⟨rfl,?_⟩
  intro k used
  rcases List.mem_pair.mp used with rfl | rfl
  · exact base l hl
  · exact base m hm

theorem close_exhausts (s : Mixed) (r : Clause Nat) :
    additions s r (close (plan s r)) ⊆ close (plan s r) := by
  intro c hc
  have inside := (run_sublist (plan s r) (pool s).length).subset
  have inPool := additions_inside s r inside hc
  rw [← close_fixed (plan s r)]
  exact List.mem_filter.mpr ⟨inPool,Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr hc))⟩

theorem tick_exact (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    {known : CNF Nat} (sub : known.Sublist (pool s)) {a : Nat → Bool}
    (board : s.1.Holds a) (frame : (Relaxation.binaryFrame s).eval a = true)
    (denied : r.eval a = false) :
    (tick (plan s r) known).eval a = true ↔ known.eval a = true := by
  constructor
  · intro more
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp more c ((tick_carries (p := plan s r) sub).subset hc)
  · intro old
    have ext : (Relaxation.binaryFrame (augment s known)).eval a = true := by
      rw [augmented_frame s sub.subset,CNF.eval_append,frame,old]
      rfl
    have focus : r ∈ (augment s known).2 ∨ r = [] := used.imp (List.mem_append_left _) id
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hc).2 with carried | learned
    · exact (CNF.eval_eq_true_iff ..).mp old c (List.contains_iff_mem.mp carried)
    · exact PairDenial.learned_sound (augment s known) focus (List.contains_iff_mem.mp learned) board ext denied

theorem rounds_sound (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = []) {a : Nat → Bool}
    (board : s.1.Holds a) (frame : (Relaxation.binaryFrame s).eval a = true)
    (denied : r.eval a = false) (n : Nat) : (run (plan s r) n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,Function.iterate_succ_apply']
    exact (tick_exact s used (run_sublist (plan s r) n) board frame denied).mpr ih

theorem closure_sound (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = []) {a : Nat → Bool}
    (board : s.1.Holds a) (frame : (Relaxation.binaryFrame s).eval a = true)
    (denied : r.eval a = false) : (close (plan s r)).eval a = true :=
  rounds_sound s used board frame denied _

theorem refutes_sound (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (bad : refutesWith (pool s) s r = true) {a : Nat → Bool} (board : s.1.Holds a)
    (frame : (Relaxation.binaryFrame s).eval a = true) : r.eval a = true := by
  let g := close (plan s r)
  let ext := augment s g
  apply Bool.eq_true_of_not_eq_false
  intro denied
  have focus : r ∈ ext.2 ∨ r = [] := used.imp (List.mem_append_left _) id
  have inside : g ⊆ pool s := (run_sublist (plan s r) (pool s).length).subset
  have valid : (Relaxation.binaryFrame ext).eval a = true := by
    change (Relaxation.binaryFrame (augment s g)).eval a = true
    rw [augmented_frame s inside,CNF.eval_append,frame,closure_sound s used board frame denied]
    rfl
  exact Bool.false_ne_true (denied.symm.trans (Feedback.refutes_sound ext focus bad board valid))

def drop (cs : CNF Nat) (s : Mixed) (r : Clause Nat) : Bool :=
  Prune.ternary r && refutesWith cs s r

def pruneWith (cs : CNF Nat) (s : Mixed) : Mixed := (s.1,s.2.filter fun r => !drop cs s r)

theorem frame_stays (cs : CNF Nat) (s : Mixed) : Relaxation.binaryFrame (pruneWith cs s) = Relaxation.binaryFrame s := by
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
    Feedback.Units.Model (pruneWith (pool s) s) a ↔ Feedback.Units.Model s a := by
  constructor
  · intro reduced
    have frame := Relaxation.binary_frame_keeps reduced
    rw [frame_stays] at frame
    refine ⟨reduced.1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases removed : drop (pool s) s r
    · exact (CNF.eval_eq_true_iff ..).mp reduced.2 r (List.mem_filter.mpr ⟨used,by simp [removed]⟩)
    · exact refutes_sound s (.inl used) (Bool.and_eq_true_iff.mp removed).2 reduced.1 frame
  · intro model
    exact ⟨model.1,(CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp used).1⟩

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  let cs := pool s
  if refutesWith cs s [] then some false
  else PairDenial.attempt rank cap held width (pruneWith cs s)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  simp only [attempt] at hit
  split at hit
  · rename_i h
    obtain rfl := Option.some.inj hit
    exact iff_of_false Bool.false_ne_true (by
      rintro ⟨a,board,ordinary⟩
      have frame := Relaxation.binary_frame_keeps (s := s) (a := a) ⟨board,ordinary⟩
      exact Bool.false_ne_true (refutes_sound s (r := []) (.inr rfl) h board frame))
  · exact (PairDenial.attempt_exact hit).trans (exists_congr (prune_exact s))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width (Raw.decode f)).orElse fun _ => PairDenial.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact PairDenial.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : PairDenial.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (PairDenial.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial.FixedPoint
