import ResidualContextGroundSeparatorPairQuotientClosureNative

/-! Refute a boundary phase using its narrow consequences even when wide rows survive. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1150000
attribute [local irreducible] Factor.collect Pair.pieces Pair.packets Raw.decode Quotient.Closure.solveCNF
  Quotient.Closure.attempt

def binaryFrame (s : Mixed) : CNF Nat := s.2.filter AffineBinaryAbsorption.binary

def narrowBoard (s : Mixed) : XORSAT.System := s.1.filter Split.narrowRow

theorem narrow_board (s : Mixed) : AffineWidthTwo.Narrow (narrowBoard s) :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

def binaryQuery (s : Mixed) : CNF Nat := binaryFrame s ++ AffineWidthTwo.asCNF (narrowBoard s)

theorem binary_query_width (s : Mixed) : ProjectedPins.Binary (binaryQuery s) := by
  intro r hr
  rcases List.mem_append.mp hr with initial | added
  · exact of_decide_eq_true (List.mem_filter.mp initial).2
  · exact AffineWidthTwo.asCNF_width _ r added

theorem binary_query_exact (s : Mixed) (a : Nat → Bool) :
    (binaryQuery s).eval a = true ↔ (binaryFrame s).eval a = true ∧ (narrowBoard s).Holds a := by
  simp only [binaryQuery,CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact (narrow_board s)]

theorem binary_frame_keeps {s : Mixed} {a : Nat → Bool} (model : Feedback.Units.Model s a) :
    (binaryFrame s).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp hr).1

theorem binary_query_keeps {s : Mixed} {a : Nat → Bool} (model : Feedback.Units.Model s a) :
    (binaryQuery s).eval a = true :=
  (binary_query_exact s a).mpr ⟨binary_frame_keeps model,fun e he => model.1 e (List.mem_filter.mp he).1⟩

theorem ambient_keeps {s : Mixed} {a : Nat → Bool} (model : Feedback.Units.Model s a) :
    (ContextGround.ambient s).Holds a :=
  (AffineRelativeBasis.holds_append ..).mpr ⟨model.1,ContextComponent.frame_facts_hold model.2⟩

def refutes (s : Mixed) : Bool :=
  let base := binaryFrame s
  if TwoSAT.solve (base ++ AffineWidthTwo.asCNF (narrowBoard s)) then
    !(XORSAT.solve (s.1 ++ AffineFrameConsequences.hull base))
  else true

private theorem refutes_formula (s : Mixed) : refutes s =
    (if TwoSAT.solve (binaryQuery s) then !(XORSAT.solve (ContextGround.ambient s)) else true) := rfl

theorem refutes_sound {s : Mixed} (h : refutes s = true) : ¬ Satisfiable s := by
  rintro ⟨a,board,frame⟩
  have model : Feedback.Units.Model s a := ⟨board,frame⟩
  have binary := (TwoSAT.solve_eq_true_iff _).mpr ⟨binary_query_width s,⟨a,binary_query_keeps model⟩⟩
  have affine := (XORSAT.solve_eq_true_iff _).mpr ⟨a,ambient_keeps model⟩
  simp only [refutes_formula,binary,affine,ite_true,Bool.not_true] at h
  cases h

theorem refutes_of_narrow_inconsistent {s : Mixed} (narrow : AffineWidthTwo.Narrow s.1)
    (no : ¬ Satisfiable (s.1,binaryFrame s)) : refutes s = true := by
  have equal : narrowBoard s = s.1 := List.filter_eq_self.mpr fun e he => decide_eq_true (narrow e he)
  cases ans : TwoSAT.solve (binaryQuery s)
  · simp only [refutes_formula,ans,Bool.false_eq_true,ite_false]
  · obtain ⟨a,ha⟩ := ((TwoSAT.solve_eq_true_iff _).mp ans).2
    have h := (binary_query_exact s a).mp ha
    rw [equal] at h
    exact (no ⟨a,h.2,h.1⟩).elim

def collect (rank cap held width : Nat) (ps : List Mixed) : Option Bool :=
  if ps.any refutes then some false else Factor.collect rank cap held width ps

private theorem collect_retains {rank cap held width : Nat} {ps : List Mixed} {answer : Bool}
    (prior : Factor.collect rank cap held width ps = some answer) : collect rank cap held width ps = some answer := by
  unfold collect
  split
  · rename_i anyFound
    cases answer
    · rfl
    · obtain ⟨p,used,h⟩ := List.any_eq_true.mp anyFound
      exact (refutes_sound h ((Factor.ask_exact ((Factor.collect_true ..).mp prior p used)).mp rfl)).elim
  · exact prior

theorem collect_exact {rank cap held width : Nat} {ps : List Mixed} {answer : Bool}
    (hit : collect rank cap held width ps = some answer) :
    answer = true ↔ ∀ p ∈ ps,Satisfiable p := by
  unfold collect at hit
  split at hit
  · rename_i anyFound
    obtain rfl := Option.some.inj hit
    obtain ⟨p,used,h⟩ := List.any_eq_true.mp anyFound
    exact iff_of_false (by decide) fun each => refutes_sound h (each p used)
  · cases answer
    · obtain ⟨p,used,bad⟩ := (Factor.collect_false ..).mp hit
      exact iff_of_false (by decide) fun each => Bool.false_ne_true ((Factor.ask_exact bad).mpr (each p used))
    · exact iff_of_true rfl fun p used => (Factor.ask_exact ((Factor.collect_true ..).mp hit p used)).mp rfl

def side (rank cap held width : Nat) (p : TwoCut.Pins) (ps : List Mixed) (b : Pair.Bits) : Option Bool :=
  collect rank cap held width (Pair.pieces p ps b)

theorem side_exact {rank cap held width : Nat} {q : Pair.Query} {b : Pair.Bits} {answer : Bool}
    (hit : side rank cap held width q.2 (Pair.packets q) b = some answer) : answer = true ↔ Pair.Admits q b :=
  (collect_exact hit).trans (Pair.pieces_exact q b).symm

theorem side_retains {rank cap held width : Nat} {p : TwoCut.Pins} {ps : List Mixed} {b : Pair.Bits} {answer : Bool}
    (prior : Pair.side rank cap held width p ps b = some answer) : side rank cap held width p ps b = some answer :=
  collect_retains prior

theorem side_refutes {rank cap held width : Nat} {p : TwoCut.Pins} {ps : List Mixed} {b : Pair.Bits} {s : Mixed}
    (inParts : s ∈ Pair.pieces p ps b) (reject : refutes s = true) :
    side rank cap held width p ps b = some false := by
  have found := List.any_eq_true.mpr ⟨s,inParts,reject⟩
  simp only [side,collect,found,ite_true]

def profile (rank cap held width : Nat) (q : Pair.Query) : TwoCut.Profile :=
  let packets := Pair.packets q
  TwoCut.tabulate (side rank cap held width q.2 packets)

theorem profile_exact {rank cap held width : Nat} {q : Pair.Query} {b : Pair.Bits} {answer : Bool}
    (hit : TwoCut.valueAt b (profile rank cap held width q) = some answer) :
    answer = true ↔ Pair.Admits q b := by
  rw [profile,TwoCut.value_tabulate] at hit
  exact side_exact hit

def observe (rank cap held width : Nat) (q : Pair.Query) : CNF Nat :=
  Pair.emit q.2 (profile rank cap held width q)

theorem observe_retains {rank cap held width : Nat} {q : Pair.Query} :
    Pair.observe rank cap held width q ⊆ observe rank cap held width q := by
  intro r used
  obtain ⟨b,seen,rfl⟩ := List.mem_map.mp used
  obtain ⟨all,hit⟩ := List.mem_filter.mp seen
  change (TwoCut.valueAt b (Pair.profile rank cap held width q) == some false) = true at hit
  rw [Pair.profile,TwoCut.value_tabulate] at hit
  exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨all,by
    simp only [profile,TwoCut.value_tabulate,side_retains (beq_iff_eq.mp hit),beq_self_eq_true]⟩,rfl⟩

theorem observe_sound {rank cap held width : Nat} {q : Pair.Query} {r : Clause Nat} {a : Nat → Bool}
    (used : r ∈ observe rank cap held width q) (model : Feedback.Units.Model q.1 a) : r.eval a = true := by
  obtain ⟨b,good,rfl⟩ := List.mem_map.mp used
  have denied : TwoCut.valueAt b (profile rank cap held width q) = some false :=
    beq_iff_eq.mp (List.mem_filter.mp good).2
  exact (Pair.deny_exact ..).mpr fun ⟨left,right⟩ => Bool.false_ne_true ((profile_exact denied).mpr ⟨a,model,left,right⟩)

def learn (rank cap held width : Nat) (s : Mixed) : CNF Nat :=
  (Pair.orderedPairs (Split.candidates s)).flatMap fun p => observe rank cap held width (s,p)

theorem learn_retains {rank cap held width : Nat} {s : Mixed} :
    Pair.learn rank cap held width s ⊆ learn rank cap held width s := by
  intro r used
  obtain ⟨p,inPool,offered⟩ := List.mem_flatMap.mp used
  exact List.mem_flatMap.mpr ⟨p,inPool,observe_retains offered⟩

def enrich (rank cap held width : Nat) (s : Mixed) : Mixed := (s.1,s.2 ++ learn rank cap held width s)

theorem enrich_exact (rank cap held width : Nat) (s : Mixed) (a : Nat → Bool) :
    Feedback.Units.Model (enrich rank cap held width s) a ↔ Feedback.Units.Model s a := by
  change s.1.Holds a ∧ (s.2 ++ learn rank cap held width s).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
  intro r hr
  obtain ⟨p,_,offered⟩ := List.mem_flatMap.mp hr
  exact observe_sound (q := (s,p)) offered h

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Quotient.Closure.attempt rank cap held width (enrich rank cap held width s)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Quotient.Closure.solveCNF rank cap held width f).orElse fun _ => attempt rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (Quotient.Closure.attempt_exact h).trans (exists_congr (enrich_exact rank cap held width s))

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at h
  cases old : Quotient.Closure.solveCNF rank cap held width f with
  | none =>
    rw [old,Option.orElse_none] at h
    exact (attempt_exact h).trans (Raw.decode_sat f)
  | some a =>
    rw [old,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact Quotient.Closure.solve_cnf_exact old

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : Quotient.Closure.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  rw [solveCNF,h,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation
