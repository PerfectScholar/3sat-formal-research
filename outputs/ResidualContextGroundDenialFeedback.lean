import ResidualContextGroundConditionedBinaryNative

/-! Exchange unit consequences under a target denial using one fixed binary frame. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open AffineClauseVolume (Satisfiable literal_false)
open PinSummary.ExteriorScope
open SharedAffineDenialReplay (Book Cut survives)

set_option maxHeartbeats 1100000
attribute [local irreducible] GuardImplicationTable.build Conditioned.core
  SharedAffineDenialReplay.build SharedAffineDenialReplay.condition SharedAffineDenialReplay.survives
  Conditioned.attempt Conditioned.solveCNF Raw.decode

abbrev Table := List (Literal Nat × Clause Nat)
abbrev Env := Book × (Clause Nat × Table)

def exclusions (o : GuardImplicationTable.Oracle) (pool : Clause Nat) (l : Literal Nat) : Clause Nat :=
  (pool.filter (GuardImplicationTable.precedes o l)).map Std.Sat.Literal.negate

def cachedCore (s : Mixed) (f : CNF Nat) (o : GuardImplicationTable.Oracle) : XORSAT.System :=
  (s.1 ++ AffineFrameConsequences.collect (o,AffineFrameConsequences.catalog f)) ++
    s.2.distinctVars.map Conditioned.zeroLabel

theorem cached_core_eq (s : Mixed) :
    cachedCore s (Relaxation.binaryFrame s) (GuardImplicationTable.build (Relaxation.binaryFrame s)) =
      Conditioned.core s := by
  rw [cachedCore,Conditioned.core,ContextGround.ambient]
  rfl

def prepare (s : Mixed) : Env :=
  let frame := Relaxation.binaryFrame s
  let pool := GuardImplicationTable.vertices frame
  let o := GuardImplicationTable.build frame
  (SharedAffineDenialReplay.build (cachedCore s frame o),pool,
    GuardImplicationTable.recordRows pool (exclusions o pool))

theorem prepared_book (s : Mixed) : (prepare s).1 = SharedAffineDenialReplay.build (Conditioned.core s) := by
  change SharedAffineDenialReplay.build
    (cachedCore s (Relaxation.binaryFrame s) (GuardImplicationTable.build (Relaxation.binaryFrame s))) = _
  rw [cached_core_eq]

def tick (p : Env) (r known : Clause Nat) : Clause Nat :=
  let t := SharedAffineDenialReplay.condition p.1 (r ++ known)
  p.2.1.filter fun l => known.contains l || !survives p.1 t (GuardImplicationTable.read p.2.2 l)

def close (p : Env) (r : Clause Nat) : Clause Nat :=
  (tick p r)^[p.2.1.length] []

def refutes (p : Env) (r : Clause Nat) : Bool :=
  let t := SharedAffineDenialReplay.condition p.1 (r ++ close p r)
  !survives p.1 t []

private theorem filter_shape (p : Env) (r : Clause Nat) (n : Nat) :
    ∃ f : Literal Nat → Bool, (tick p r)^[n] [] = p.2.1.filter f := by
  cases n with
  | zero => exact ⟨fun _ => false,by simp⟩
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ⟨_,rfl⟩

theorem tick_sublist (p : Env) (r known : Clause Nat) : (tick p r known).Sublist p.2.1 :=
  List.filter_sublist

theorem close_sublist (p : Env) (r : Clause Nat) : (close p r).Sublist p.2.1 := by
  obtain ⟨f,eq⟩ := filter_shape p r p.2.1.length
  rw [close,eq]
  exact List.filter_sublist

theorem grows (p : Env) (r : Clause Nat) (f : Literal Nat → Bool) :
    (p.2.1.filter f).Sublist (tick p r (p.2.1.filter f)) := by
  let old := p.2.1.filter f
  let new := tick p r old
  have keep : new.filter f = old := by
    change (p.2.1.filter _).filter f = p.2.1.filter f
    rw [List.filter_filter]
    apply List.filter_congr
    intro l used
    cases take : f l
    · simp
    · simp [old,used,take]
  change old.Sublist new
  exact keep ▸ List.filter_sublist

private theorem stable_in (p : Env) (r : Clause Nat) (k : Nat) (start : Clause Nat)
    (canon : ∃ f : Literal Nat → Bool,start = p.2.1.filter f)
    (enough : p.2.1.length ≤ start.length + k) :
    tick p r ((tick p r)^[k] start) = (tick p r)^[k] start := by
  induction k generalizing start with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at *
    obtain ⟨f,rfl⟩ := canon
    have sub := grows p r f
    exact (sub.eq_of_length_le ((tick_sublist p r _).length_le.trans enough)).symm
  | succ k ih =>
    by_cases done : tick p r start = start
    · have same : ∀ i, (tick p r)^[i] start = start := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => rw [Function.iterate_succ_apply',ih,done]
      rw [same,done]
    · have larger : start.length < (tick p r start).length := by
        obtain ⟨f,rfl⟩ := canon
        have sub := grows p r f
        exact Nat.lt_of_not_ge fun short => done (sub.eq_of_length_le short).symm
      rw [Function.iterate_succ_apply]
      exact ih _ ⟨_,rfl⟩ (by omega)

theorem close_fixed (p : Env) (r : Clause Nat) : tick p r (close p r) = close p r := by
  exact stable_in p r p.2.1.length [] ⟨fun _ => false,by simp⟩ (by simp)

theorem round_count (s : Mixed) : (prepare s).2.1.length = 2 * (Relaxation.binaryFrame s).numVars := by
  change (GuardImplicationTable.vertices (Relaxation.binaryFrame s)).length = _
  rw [GuardImplicationTable.vertices_size]
  omega

private theorem frame_width (s : Mixed) : ∀ c ∈ Relaxation.binaryFrame s,c.length ≤ 2 :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

private theorem ordinary_label (s : Mixed) {v : Nat} (used : v ∈ s.2.vars) :
    v ∈ XORSAT.labels (Conditioned.core s) := by
  rw [Conditioned.core]
  exact XORSAT.mem_labels.mpr ⟨Conditioned.zeroLabel v,List.mem_append_right _
    (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used)),by simp [Conditioned.zeroLabel]⟩

private theorem pool_covers (s : Mixed) {c : Clause Nat} (subset : c ⊆ (prepare s).2.1) :
    SharedAffineDenialReplay.Covers (Conditioned.core s) c := by
  intro l used
  have name := (GuardImplicationTable.vertices_mem _ l).mp (subset used)
  obtain ⟨row,listed,sign,inside⟩ := CNF.mem_vars.mp name
  exact ordinary_label s (CNF.mem_vars.mpr ⟨row,(List.mem_filter.mp listed).1,sign,inside⟩)

private theorem row_covers (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = []) :
    SharedAffineDenialReplay.Covers (Conditioned.core s) r := by
  intro l hl
  rcases used with listed | rfl
  · exact ordinary_label s (CNF.mem_vars.mpr ⟨r,listed,l.2,hl⟩)
  · simp at hl

theorem read_exclusions (s : Mixed) {l : Literal Nat} (used : l ∈ (prepare s).2.1) :
    GuardImplicationTable.read (prepare s).2.2 l =
      exclusions (GuardImplicationTable.build (Relaxation.binaryFrame s)) (prepare s).2.1 l := by
  have seen : l ∈ GuardImplicationTable.vertices (Relaxation.binaryFrame s) := used
  simp only [prepare,GuardImplicationTable.read_records,ite_eq_left seen]

private theorem exclusion_covers (s : Mixed) {l : Literal Nat} (used : l ∈ (prepare s).2.1) :
    SharedAffineDenialReplay.Covers (Conditioned.core s) (GuardImplicationTable.read (prepare s).2.2 l) := by
  rw [read_exclusions s used]
  intro k hk
  obtain ⟨v,inPool,rfl⟩ := List.mem_map.mp hk
  exact pool_covers s (c := [v]) (fun _ h => List.mem_singleton.mp h ▸ (List.mem_filter.mp inPool).1) v (by simp)

theorem exclusions_follow (s : Mixed) {l : Literal Nat} (used : l ∈ (prepare s).2.1) {a : Nat → Bool}
    (frame : (Relaxation.binaryFrame s).eval a = true) (active : l.eval a = true) :
    (GuardImplicationTable.read (prepare s).2.2 l).eval a = false := by
  rw [read_exclusions s used]
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨k,withNeg,eq⟩ := (Clause.eval_eq_true_iff ..).mp yes
  obtain ⟨v,ok,rfl⟩ := List.mem_map.mp withNeg
  have forced := ((GuardImplicationTable.precedes_exact (frame_width s) l v).mp (List.mem_filter.mp ok).2) a frame active
  have isSign : a v.1 = v.2 := beq_iff_eq.mp forced
  change a v.1 = !v.2 at eq
  rw [isSign] at eq
  revert eq
  cases v.2 <;> decide

theorem affine_extension_exact (s : Mixed) {r known : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (knownScope : known ⊆ (prepare s).2.1) {l : Literal Nat} (inPool : l ∈ (prepare s).2.1) :
    survives (prepare s).1 (SharedAffineDenialReplay.condition (prepare s).1 (r ++ known))
      (GuardImplicationTable.read (prepare s).2.2 l) = true ↔
      ∃ a, (Conditioned.core s).Holds a ∧ (r ++ known).eval a = false ∧
        (GuardImplicationTable.read (prepare s).2.2 l).eval a = false := by
  have first : SharedAffineDenialReplay.Covers (Conditioned.core s) (r ++ known) := by
    intro k hk
    exact (List.mem_append.mp hk).elim (row_covers s used k) (pool_covers s knownScope k)
  rw [prepared_book]
  exact SharedAffineDenialReplay.survives_exact (Conditioned.core s) first (exclusion_covers s inPool)

theorem denial_append (r q : Clause Nat) (a : Nat → Bool) :
    (r ++ q).eval a = false ↔ r.eval a = false ∧ q.eval a = false := by
  simp only [Clause.eval,List.any_append,Bool.or_eq_false_iff]

theorem learned_exact (s : Mixed) {r known : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (knownScope : known ⊆ (prepare s).2.1) {l : Literal Nat} :
    l ∈ tick (prepare s) r known ↔ l ∈ (prepare s).2.1 ∧
      (l ∈ known ∨ ¬ ∃ a, (Conditioned.core s).Holds a ∧ (r ++ known).eval a = false ∧
        (GuardImplicationTable.read (prepare s).2.2 l).eval a = false) := by
  simp only [tick,List.mem_filter]
  apply and_congr_right
  intro listed
  rw [Bool.or_eq_true_iff,List.contains_iff_mem,Bool.not_eq_true',Bool.eq_false_iff]
  exact or_congr Iff.rfl (not_congr (affine_extension_exact s used knownScope listed))

theorem tick_monotone (s : Mixed) {r small large : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (inside : small ⊆ large) (scope : large ⊆ (prepare s).2.1) :
    tick (prepare s) r small ⊆ tick (prepare s) r large := by
  intro l learned
  obtain ⟨listed,old | failed⟩ := (learned_exact s used (fun _ h => scope (inside h))).mp learned
  · exact (learned_exact s used scope).mpr ⟨listed,Or.inl (inside old)⟩
  · apply (learned_exact s used scope).mpr
    refine ⟨listed,Or.inr ?_⟩
    rintro ⟨a,model,off,excluded⟩
    have ⟨target,offLarge⟩ := (denial_append r large a).mp off
    have offSmall : small.eval a = false := by
      apply Bool.eq_false_iff.mpr
      intro found
      obtain ⟨v,lv,bit⟩ := (Clause.eval_eq_true_iff ..).mp found
      exact Bool.false_ne_true (offLarge.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨v,inside lv,bit⟩))
    exact failed ⟨a,model,(denial_append r small a).mpr ⟨target,offSmall⟩,excluded⟩

theorem close_least (s : Mixed) {r fixed : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (scope : fixed ⊆ (prepare s).2.1) (stays : tick (prepare s) r fixed = fixed) :
    close (prepare s) r ⊆ fixed := by
  have h (n : Nat) : (tick (prepare s) r)^[n] [] ⊆ fixed := by
    induction n with
    | zero => exact List.nil_subset _
    | succ n smaller =>
      rw [Function.iterate_succ_apply',← stays]
      exact tick_monotone s used smaller scope
  exact h _

theorem tick_sound (s : Mixed) {r known : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (knownScope : known ⊆ (prepare s).2.1) {a : Nat → Bool}
    (ambient : (Conditioned.core s).Holds a) (frame : (Relaxation.binaryFrame s).eval a = true)
    (denial : r.eval a = false) (old : known.eval a = false) :
    (tick (prepare s) r known).eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro has
  obtain ⟨l,listed,bit⟩ := (Clause.eval_eq_true_iff ..).mp has
  obtain ⟨inPool,status⟩ := List.mem_filter.mp listed
  change (known.contains l || !survives (prepare s).1
    (SharedAffineDenialReplay.condition (prepare s).1 (r ++ known))
      (GuardImplicationTable.read (prepare s).2.2 l)) = true at status
  rcases Bool.or_eq_true_iff.mp status with prior | no
  · exact Bool.false_ne_true (old.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,List.contains_iff_mem.mp prior,bit⟩))
  · have every := exclusions_follow s inPool frame (beq_iff_eq.mpr bit)
    have pins := (denial_append r known a).mpr ⟨denial,old⟩
    have yes := (affine_extension_exact s used knownScope inPool).mpr ⟨a,ambient,pins,every⟩
    rw [yes] at no
    contradiction

theorem close_sound (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = []) {a : Nat → Bool}
    (ambient : (Conditioned.core s).Holds a) (frame : (Relaxation.binaryFrame s).eval a = true)
    (denial : r.eval a = false) : (close (prepare s) r).eval a = false := by
  have round (n : Nat) : ((tick (prepare s) r)^[n] []).eval a = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨f,list⟩ := filter_shape (prepare s) r n
      have subset : (tick (prepare s) r)^[n] [] ⊆ (prepare s).2.1 := by
        rw [list]
        exact List.filter_sublist.subset
      exact tick_sound s used subset ambient frame denial ih
  exact round _

theorem closed_extension (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = []) :
    refutes (prepare s) r = false ↔
      ∃ a, (Conditioned.core s).Holds a ∧ r.eval a = false ∧ (close (prepare s) r).eval a = false := by
  have loaded : SharedAffineDenialReplay.Covers (Conditioned.core s) (r ++ close (prepare s) r) := by
    intro l hl
    exact (List.mem_append.mp hl).elim (row_covers s used l)
      (pool_covers s (close_sublist (prepare s) r).subset l)
  have exact' := SharedAffineDenialReplay.survives_exact (Conditioned.core s) (q := []) loaded
    (fun _ h => by simp at h)
  rw [refutes,Bool.not_eq_false',prepared_book]
  exact exact'.trans (exists_congr fun _ => by simp only [Clause.eval_nil,and_true,denial_append])

theorem refutes_sound (s : Mixed) {r : Clause Nat} (used : r ∈ s.2 ∨ r = [])
    (bad : refutes (prepare s) r = true) {a : Nat → Bool}
    (board : s.1.Holds a) (frame : (Relaxation.binaryFrame s).eval a = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro denial
  have ambient := Conditioned.core_model s board frame
  have live := (closed_extension s used).mpr ⟨a,ambient,denial,close_sound s used ambient frame denial⟩
  exact Bool.false_ne_true (live.symm.trans bad)

def drop (p : Env) (r : Clause Nat) : Bool := Prune.ternary r && refutes p r

def pruneWith (p : Env) (s : Mixed) : Mixed := (s.1,s.2.filter fun r => !drop p r)

theorem frame_stays (p : Env) (s : Mixed) : Relaxation.binaryFrame (pruneWith p s) = Relaxation.binaryFrame s := by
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
    Feedback.Units.Model (pruneWith (prepare s) s) a ↔ Feedback.Units.Model s a := by
  constructor
  · intro reduced
    have frame := Relaxation.binary_frame_keeps reduced
    rw [frame_stays] at frame
    refine ⟨reduced.1,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases removed : drop (prepare s) r
    · exact (CNF.eval_eq_true_iff ..).mp reduced.2 r (List.mem_filter.mpr ⟨used,by simp [removed]⟩)
    · exact refutes_sound s (.inl used) (Bool.and_eq_true_iff.mp removed).2 reduced.1 frame
  · intro model
    exact ⟨model.1,(CNF.eval_eq_true_iff ..).mpr fun r used =>
      (CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp used).1⟩

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  let p := prepare s
  if refutes p [] then some false else Conditioned.attempt rank cap held width (pruneWith p s)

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
  · exact (Conditioned.attempt_exact hit).trans (exists_congr (prune_exact s))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width (Raw.decode f)).orElse fun _ => Conditioned.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact Conditioned.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : Conditioned.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (Conditioned.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Prune.Conditioned.Feedback
