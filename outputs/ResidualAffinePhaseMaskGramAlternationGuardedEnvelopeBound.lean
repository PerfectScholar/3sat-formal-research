import ResidualAffinePhaseMaskGramAlternationGuardedEnvelope

/-! The scan introduces no new names. Compact frames and strict affine
descent bound both the size of an intermediate board and the number of scans. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Cofactor (Assignment)
open AffineRows (Equations encNames encSystem)
open AffineClauseVolume (worlds mem_worlds nonempty_worlds)

set_option maxHeartbeats 1800000

def alphabet (q : Query) : List Nat := XORSAT.labels q.1 ++ q.2.distinctVars

def BodyLocal (ns : List Nat) (cs : CNF Nat) : Prop :=
  ∀ c ∈ cs, ∀ l ∈ c, l.1 ∈ ns

def Scoped (ns : List Nat) (q : Query) : Prop := Support.Local ns q.1 ∧ BodyLocal ns q.2

theorem input_scoped (q : Query) : Scoped (alphabet q) q := by
  refine ⟨fun e he v hv => ?_,fun c hc l hl => ?_⟩
  · exact List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  · exact List.mem_append_right _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩))

theorem BodyLocal.names {ns : List Nat} {cs : CNF Nat} (sc : BodyLocal ns cs) :
    cs.distinctVars ⊆ ns := by
  intro v used
  obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  exact sc c hc (v,b) hb

private theorem local_append {ns : List Nat} {F G : Equations}
    (f : Support.Local ns F) (g : Support.Local ns G) : Support.Local ns (F ++ G) :=
  fun e he => (List.mem_append.mp he).elim (f e) (g e)

private theorem pin_local {ns : List Nat} {v : Nat} (b : Bool) (used : v ∈ ns) :
    Support.Local ns [AffineClauseLearning.pin (v,b)] := by
  intro e he w hw
  obtain rfl := List.mem_singleton.mp he
  have eq : w = v := by simpa [AffineClauseLearning.pin] using hw
  exact eq ▸ used

private theorem restrict_local {ns : List Nat} {cs : CNF Nat} (loc : BodyLocal ns cs)
    (v : Nat) (b : Bool) : BodyLocal ns (cs.restrict v b) := by
  intro c used l hl
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp used
  subst c
  exact loc r (List.mem_filter.mp hr).1 l (List.mem_filter.mp hl).1

theorem slice_scoped {ns : List Nat} {q : Query} {v : Nat} (loc : Scoped ns q)
    (used : v ∈ ns) (b : Bool) : Scoped ns (slice q v b) :=
  ⟨local_append (pin_local b used) loc.1,restrict_local loc.2 v b⟩

private theorem learned_local {ns : List Nat} {cs : CNF Nat} (scope : BodyLocal ns cs) :
    Support.Local ns (Implication.learn cs) := by
  let body := Implication.binary cs
  let o := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build body
  have names : body.distinctVars ⊆ ns := by
    apply BodyLocal.names
    intro c used
    exact scope c (List.mem_filter.mp used).1
  intro e he
  change e ∈ Implication.chart o body.distinctVars at he
  cases dead : o.1 with
  | true =>
    have eq : e = ⟨[],true⟩ := by simpa [Implication.chart,dead] using he
    simp [eq]
  | false =>
    simp only [Implication.chart,dead,Bool.false_eq_true,ite_false] at he
    obtain ⟨v,used,rfl⟩ := List.mem_map.mp he
    cases h : Implication.representative o body.distinctVars v with
    | none => simp [Implication.selected,h]
    | some w =>
      have other : w ∈ body.distinctVars := List.mem_of_find?_eq_some h
      intro x hx
      have both : x = v ∨ x = w := by
        simpa [Implication.selected,h,Implication.equality] using hx
      exact both.elim (fun eq => eq ▸ names used) (fun eq => eq ▸ names other)

private theorem close_scoped {ns : List Nat} {q : Query} (scope : Scoped ns q) :
    Scoped ns (RankOneClosure.close q) := by
  obtain ⟨board,body,_⟩ := RankOneClosure.iterate_scope q q.2.length
  refine ⟨fun e he => ?_,fun c hc => scope.2 c (body.subset hc)⟩
  rcases List.mem_append.mp (board he) with old | fresh
  · exact scope.1 e old
  · rcases List.mem_cons.mp fresh with rfl | later
    · simp
    · rcases List.mem_cons.mp later with rfl | pins
      · simp
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pins
        obtain ⟨c,hc,lit⟩ := List.mem_flatMap.mp hl
        exact (pin_local l.2 (scope.2 c hc l lit)) _ List.mem_cons_self

theorem normalizeSlice_scoped {ns : List Nat} {q : Query} {v : Nat}
    (scope : Scoped ns q) (used : v ∈ ns) (b : Bool) : Scoped ns (normalizeSlice q v b) := by
  obtain ⟨base,body⟩ := slice_scoped scope used b
  exact close_scoped ⟨local_append (learned_local body) base,body⟩

theorem join_local {ns : List Nat} {ts : Table} (scope : Support.names ts ⊆ ns) :
    Support.Local ns (join ts) := by
  cases h : Support.hull ts with
  | none => simp [join,h,Support.Local,impossible]
  | some F =>
    have board := (hull_shape h).1
    intro e he v hv
    have rowHit : e ∈ F := by simpa [join,h] using he
    exact scope ((board e rowHit).subset hv)

theorem guard_local {ns : List Nat} {q : Query} {v : Nat} (scope : Scoped ns q) (used : v ∈ ns) :
    Support.Local ns (atGuard q v) := by
  apply join_local
  apply names_subset_iff.mpr
  intro t mem
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (normalizeSlice_scoped scope used false).1
  · exact (normalizeSlice_scoped scope used true).1

theorem start_names {ns : List Nat} {F : Equations} (scope : Support.Local ns F) :
    Support.names (start F) ⊆ ns := by
  apply names_subset_iff.mpr
  intro t used
  obtain rfl := List.mem_singleton.mp used
  exact scope

private theorem pooled_local {ns : List Nat} {q : Query} (scope : Scoped ns q) :
    Support.Local ns (harvest q ++ q.1) := by
  refine local_append ?_ scope.1
  intro e used
  obtain ⟨v,mem,row⟩ := List.mem_flatMap.mp used
  exact guard_local scope (scope.2.names mem) e row

theorem sweep_scoped {ns : List Nat} {q : Query} (scope : Scoped ns q) : Scoped ns (sweep q) := by
  refine ⟨?_,by simpa only [sweep_body] using scope.2⟩
  by_cases h : same (nextFrame q) q.1 = true
  · simpa only [sweep,h,ite_true] using scope.1
  · rw [show sweep q = (nextFrame q,q.2) by simp [sweep,h]]
    change Support.Local ns (join (start (harvest q ++ q.1)))
    exact join_local (start_names (pooled_local scope))

def boardBudget (ns : List Nat) : Nat := envelopeBits ns + (encSystem impossible).length

theorem compress_bounded {ns : List Nat} {F : Equations} (scope : Support.Local ns F) :
    (encSystem (compressFrame F)).length ≤ boardBudget ns := by
  cases h : Support.hull (start F) with
  | none => simp [compressFrame,join,h,boardBudget]
  | some G =>
    have equation : region (start F) [] false = start F := by
      simp [region,start,Support.masked,product,multiply]
    have size := envelope_size (start_names scope) (by simp [Support.Local])
      (show Support.hull (region (start F) [] false) = some G by rw [equation]; exact h)
    simpa [compressFrame,join,h,boardBudget] using
      size.trans (Nat.le_add_right _ (encSystem impossible).length)

theorem step_bounded {ns : List Nat} {q : Query} (scope : Scoped ns q) :
    (encSystem (sweep q).1).length ≤ max (encSystem q.1).length (boardBudget ns) := by
  by_cases h : same (nextFrame q) q.1 = true
  · simpa only [sweep,h,ite_true] using Nat.le_max_left (encSystem q.1).length (boardBudget ns)
  · have b := compress_bounded (pooled_local scope)
    rw [show sweep q = (nextFrame q,q.2) by simp [sweep,h]]
    exact b.trans (Nat.le_max_right (encSystem q.1).length (boardBudget ns))

theorem iterate_body (q : Query) (n : Nat) : (sweep^[n] q).2 = q.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',sweep_body,ih]

theorem iterate_bounded (q : Query) (n : Nat) :
    (encSystem (sweep^[n] q).1).length ≤ max (encSystem q.1).length (boardBudget (alphabet q)) := by
  have all : ∀ k, Scoped (alphabet q) (sweep^[k] q) := by
    intro k
    induction k with
    | zero => exact input_scoped q
    | succ k ih => rw [Function.iterate_succ_apply']; exact sweep_scoped ih
  induction n with
  | zero => exact Nat.le_max_left _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_bounded (all n)).trans (max_le ih (Nat.le_max_right _ _))

private theorem dead_fixed {q : Query} (dead : ¬ XORSAT.Satisfiable q.1) : sweep q = q := by
  apply (sweep_fixed_iff q).mpr
  intro v _ a on
  exact (dead ⟨a,on⟩).elim

theorem sweep_halves {q : Query} {ns : List Nat} (scope : Scoped ns q) (moved : sweep q ≠ q) :
    2 * (worlds ns.toFinset (sweep q).1).card ≤ (worlds ns.toFinset q.1).card := by
  by_cases live : XORSAT.Satisfiable (sweep q).1
  · exact proper_halves (local_covered scope.1) (local_covered (sweep_scoped scope).1)
      (sweep_inherits q) ((sweep_eq_or_strict q).resolve_left moved).2 live
  · have empty : (worlds ns.toFinset (sweep q).1).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext a
      constructor
      · exact fun h => (live ⟨_,mem_worlds.mp h⟩).elim
      · simp
    simp [empty]

theorem fixed_from_volume {q : Query} {ns : List Nat} {n : Nat}
    (scope : Scoped ns q) (bound : (worlds ns.toFinset q.1).card < 2 ^ n) :
    sweep (sweep^[n] q) = sweep^[n] q := by
  induction n generalizing q with
  | zero =>
    apply dead_fixed
    intro live
    have pos := Finset.card_pos.mpr ((nonempty_worlds (local_covered scope.1)).mpr live)
    exact (Nat.not_lt_of_ge pos) (by simpa using bound)
  | succ n ih =>
    by_cases fixed : sweep q = q
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      apply ih (sweep_scoped scope)
      have half := sweep_halves scope fixed
      rw [pow_succ] at bound
      omega

def refineFrame (q : Query) : Query := sweep^[((alphabet q).length + 1)] q

theorem refine_fixed (q : Query) : sweep (refineFrame q) = refineFrame q := by
  apply fixed_from_volume (input_scoped q)
  have initial := volume_le (alphabet q) q.1
  have positive : 0 < 2 ^ (alphabet q).length := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem refine_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (refineFrame q) a ↔ AffineUnitPropagation.Holds q a :=
  iterate_exact q _ a

theorem refine_prefixes {q : Query} (ready : PrefixRepresentable q) :
    PrefixRepresentable (refineFrame q) := iterate_prefixes ready _

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Envelope
