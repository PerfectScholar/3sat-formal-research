import ResidualContextGroundDenialFeedbackNative
import ResidualAffinePairReplay

/-! Learn forbidden joint assumptions by composing cached unary residuals. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open SharedAffineDenialReplay (Book Cut)

abbrev Priced := Literal Nat × XORSAT.Dense.System

def denyPair (l m : Literal Nat) : Clause Nat := [l.negate,m.negate]

def cached (p : Feedback.Env) (t : Cut) (l : Literal Nat) : Priced :=
  (l,AffinePairReplay.under p.1 t (GuardImplicationTable.read p.2.2 l))

def reject (b : Book) (t : Cut) (left right : Priced) : Bool :=
  !AffinePairReplay.live b t (AffineSharedElimination.scan b.1 left.2) right.2

def emit (b : Book) (t : Cut) (left : Priced) (other : List Priced) : CNF Nat :=
  let localCut := AffineSharedElimination.scan b.1 left.2
  (other.filter fun right => !AffinePairReplay.live b t localCut right.2).map
    fun right => denyPair left.1 right.1

def learned (p : Feedback.Env) (r : Clause Nat) : CNF Nat :=
  let t := SharedAffineDenialReplay.condition p.1 (r ++ Feedback.close p r)
  let rows := p.2.1.map (cached p t)
  rows.flatMap fun x => emit p.1 t x rows

def conditioned (p : Feedback.Env) (s : Mixed) (r : Clause Nat) : Mixed :=
  (s.1,s.2 ++ learned p r)

def refutes (p : Feedback.Env) (s : Mixed) (r : Clause Nat) : Bool :=
  Feedback.refutes (Feedback.prepare (conditioned p s r)) r

set_option maxHeartbeats 1250000
attribute [local irreducible] Feedback.prepare Feedback.close Feedback.refutes
  AffinePairReplay.under AffinePairReplay.live SharedAffineDenialReplay.condition
  SharedAffineDenialReplay.build Conditioned.core GuardImplicationTable.build Feedback.solveCNF
  Feedback.attempt Raw.decode AffineSharedElimination.scan

theorem emit_exact {b : Book} {t : Cut} {l : Priced} {rs : List Priced} {c : Clause Nat} :
    c ∈ emit b t l rs ↔ ∃ m ∈ rs,reject b t l m = true ∧ denyPair l.1 m.1 = c := by
  simp only [emit,reject,List.mem_map,List.mem_filter,and_assoc]

theorem learned_exact {p : Feedback.Env} {r c : Clause Nat} :
    let t := SharedAffineDenialReplay.condition p.1 (r ++ Feedback.close p r)
    c ∈ learned p r ↔
      ∃ l ∈ p.2.1,∃ m ∈ p.2.1,reject p.1 t (cached p t l) (cached p t m) = true ∧ denyPair l m = c := by
  simp only [learned,List.mem_flatMap,emit_exact,List.mem_map]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,_,⟨m,hm,rfl⟩,bad,rfl⟩
    exact ⟨l,hl,m,hm,bad,rfl⟩
  · rintro ⟨l,hl,m,hm,bad,rfl⟩
    exact ⟨_,⟨l,hl,rfl⟩,_,⟨m,hm,rfl⟩,bad,rfl⟩

theorem learned_width {p : Feedback.Env} {r c : Clause Nat} (used : c ∈ learned p r) : c.length = 2 := by
  obtain ⟨l,_,m,_,_,rfl⟩ := learned_exact.mp used
  rfl

theorem emit_count (b : Book) (t : Cut) (l : Priced) (rs : List Priced) :
    (emit b t l rs).length ≤ rs.length := by
  simp only [emit,List.length_map]
  exact List.length_filter_le _ _

theorem learned_count (p : Feedback.Env) (r : Clause Nat) :
    (learned p r).length ≤ p.2.1.length * p.2.1.length := by
  let t := SharedAffineDenialReplay.condition p.1 (r ++ Feedback.close p r)
  let rows := p.2.1.map (cached p t)
  have counts (ls : List Priced) : (ls.flatMap fun x => emit p.1 t x rows).length ≤ ls.length * rows.length := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      have head := emit_count p.1 t x rows
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  have len : rows.length = p.2.1.length := List.length_map _
  change (rows.flatMap fun x => emit p.1 t x rows).length ≤ p.2.1.length * p.2.1.length
  simpa only [len] using counts rows

private theorem ordinary_label (s : Mixed) {v : Nat} (used : v ∈ s.2.vars) :
    v ∈ XORSAT.labels (Conditioned.core s) := by
  rw [Conditioned.core]
  exact XORSAT.mem_labels.mpr ⟨Conditioned.zeroLabel v,List.mem_append_right _
    (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used)),by simp [Conditioned.zeroLabel]⟩

private theorem pool_label (s : Mixed) {l : Literal Nat} (used : l ∈ (Feedback.prepare s).2.1) :
    l.1 ∈ XORSAT.labels (Conditioned.core s) := by
  rw [Feedback.prepare] at used
  have mem : l ∈ GuardImplicationTable.vertices (Relaxation.binaryFrame s) := used
  obtain ⟨row,listed,sign,inside⟩ := CNF.mem_vars.mp ((GuardImplicationTable.vertices_mem _ _).mp mem)
  exact ordinary_label s (CNF.mem_vars.mpr ⟨row,(List.mem_filter.mp listed).1,sign,inside⟩)

private theorem forced_scope (s : Mixed) {l : Literal Nat} (used : l ∈ (Feedback.prepare s).2.1) :
    SharedAffineDenialReplay.Covers (Conditioned.core s) (GuardImplicationTable.read (Feedback.prepare s).2.2 l) := by
  rw [Feedback.read_exclusions s used]
  intro k hk
  obtain ⟨v,selected,rfl⟩ := List.mem_map.mp hk
  exact pool_label s (l := v) (List.mem_filter.mp selected).1

theorem reject_exact (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    {l m : Literal Nat} (hl : l ∈ (Feedback.prepare s).2.1) (hm : m ∈ (Feedback.prepare s).2.1) :
    let p := Feedback.prepare s
    let known := Feedback.close p r
    let t := SharedAffineDenialReplay.condition p.1 (r ++ known)
    reject p.1 t (cached p t l) (cached p t m) = true ↔
      ¬ ∃ a, (Conditioned.core s).Holds a ∧ r.eval a = false ∧ known.eval a = false ∧
        (GuardImplicationTable.read p.2.2 l).eval a = false ∧
        (GuardImplicationTable.read p.2.2 m).eval a = false := by
  let p := Feedback.prepare s
  let known := Feedback.close p r
  have haveNames : SharedAffineDenialReplay.Covers (Conditioned.core s) (r ++ known) := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · rcases used with listed | rfl
      · exact ordinary_label s (CNF.mem_vars.mpr ⟨r,listed,v.2,h⟩)
      · simp at h
    · exact pool_label s ((Feedback.close_sublist p r).subset h)
  let u := GuardImplicationTable.read p.2.2 l
  let v := GuardImplicationTable.read p.2.2 m
  have ext := AffinePairReplay.live_exact (Conditioned.core s) haveNames (forced_scope s hl) (forced_scope s hm)
  have ready : p.1 = SharedAffineDenialReplay.build (Conditioned.core s) := Feedback.prepared_book s
  simp only [reject,cached,Bool.not_eq_true',Bool.eq_false_iff]
  change ¬(AffinePairReplay.live p.1 (SharedAffineDenialReplay.condition p.1 (r ++ known))
    (AffineSharedElimination.scan p.1.1 (AffinePairReplay.under p.1 (SharedAffineDenialReplay.condition p.1 (r ++ known)) u))
      (AffinePairReplay.under p.1 (SharedAffineDenialReplay.condition p.1 (r ++ known)) v) = true) ↔ _
  rw [ready]
  exact not_congr (ext.trans (exists_congr fun a => by
    constructor
    · rintro ⟨model,off,forced⟩
      obtain ⟨target,old⟩ := (Feedback.denial_append ..).mp off
      obtain ⟨left,right⟩ := (Feedback.denial_append ..).mp forced
      exact ⟨model,Bool.eq_false_iff.mp target,Bool.eq_false_iff.mp old,
        Bool.eq_false_iff.mp left,Bool.eq_false_iff.mp right⟩
    · rintro ⟨model,target,old,left,right⟩
      exact ⟨model,(Feedback.denial_append ..).mpr ⟨Bool.eq_false_iff.mpr target,Bool.eq_false_iff.mpr old⟩,
        (Feedback.denial_append ..).mpr ⟨Bool.eq_false_iff.mpr left,Bool.eq_false_iff.mpr right⟩⟩))

theorem denies_when_joint (l m : Literal Nat) (a : Nat → Bool) :
    (denyPair l m).eval a = false ↔ l.eval a = true ∧ m.eval a = true := by
  have flipped (x : Literal Nat) : Literal.eval a x.negate = false ↔ x.eval a = true := by
    rcases x with ⟨v,b⟩
    cases b <;> cases bit : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,bit]
  simp only [denyPair,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff,flipped]

theorem learned_sound (s : Mixed) {r c : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (edge : c ∈ learned (Feedback.prepare s) r) {a : Nat → Bool} (board : s.1.Holds a)
    (frame : (Relaxation.binaryFrame s).eval a = true) (denied : r.eval a = false) : c.eval a = true := by
  obtain ⟨l,hl,m,hm,bad,rfl⟩ := learned_exact.mp edge
  apply Bool.eq_true_of_not_eq_false
  intro off
  obtain ⟨lh,mh⟩ := (denies_when_joint l m a).mp off
  have ambient := Conditioned.core_model s board frame
  exact (reject_exact s used hl hm).mp bad ⟨a,ambient,denied,Feedback.close_sound s used ambient frame denied,
    Feedback.exclusions_follow s hl frame lh,Feedback.exclusions_follow s hm frame mh⟩

theorem refutes_sound (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (bad : refutes (Feedback.prepare s) s r = true) {a : Nat → Bool} (board : s.1.Holds a)
    (frame : (Relaxation.binaryFrame s).eval a = true) : r.eval a = true := by
  let u := conditioned (Feedback.prepare s) s r
  apply Bool.eq_true_of_not_eq_false
  intro denied
  have newFrame : (Relaxation.binaryFrame u).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc => by
    obtain ⟨inForm,thin⟩ := List.mem_filter.mp hc
    rcases List.mem_append.mp inForm with old | new
    · exact (CNF.eval_eq_true_iff ..).mp frame _ (List.mem_filter.mpr ⟨old,thin⟩)
    · exact learned_sound s used new board frame denied
  have inU : r ∈ u.2 ∨ r = [] := used.imp (List.mem_append_left _) id
  exact Bool.false_ne_true (denied.symm.trans (Feedback.refutes_sound u inU bad board newFrame))

def drop (p : Feedback.Env) (s : Mixed) (r : Clause Nat) : Bool :=
  Prune.ternary r && refutes p s r

def pruneWith (p : Feedback.Env) (s : Mixed) : Mixed := (s.1,s.2.filter fun r => !drop p s r)

theorem frame_stays (p : Feedback.Env) (s : Mixed) :
    Relaxation.binaryFrame (pruneWith p s) = Relaxation.binaryFrame s := by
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
    Feedback.Units.Model (pruneWith (Feedback.prepare s) s) a ↔ Feedback.Units.Model s a := by
  constructor
  · intro reduced
    have frame := Relaxation.binary_frame_keeps reduced
    rw [frame_stays] at frame
    refine ⟨reduced.1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases removed : drop (Feedback.prepare s) s r
    · exact (CNF.eval_eq_true_iff ..).mp reduced.2 r (List.mem_filter.mpr ⟨used,by simp [removed]⟩)
    · exact refutes_sound s (.inl used) (Bool.and_eq_true_iff.mp removed).2 reduced.1 frame
  · intro model
    exact ⟨model.1,(CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp used).1⟩

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  let p := Feedback.prepare s
  if refutes p s [] then some false else Feedback.attempt rank cap held width (pruneWith p s)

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
  · exact (Feedback.attempt_exact hit).trans (exists_congr (prune_exact s))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width (Raw.decode f)).orElse fun _ => Feedback.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact Feedback.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : Feedback.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (Feedback.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback.PairDenial
