import ResidualAffineBoundarySyndrome

/-! Keep only reachable parity words, including lower and upper images of partial local decisions. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options
  (words words_exact wordTable)

set_option maxHeartbeats 1100000

def joinWords (pool a b : Pool) : Pool :=
  pool.filter fun w => a.any fun u => b.any fun v => addWord u v == w

theorem joinWords_mem (pool a b : Pool) (w : Word) :
    w ∈ joinWords pool a b ↔ w ∈ pool ∧ ∃ u ∈ a, ∃ v ∈ b, w = addWord u v := by
  simp only [joinWords,List.mem_filter,List.any_eq_true,beq_iff_eq]
  exact ⟨fun ⟨mem,u,hu,v,hv,h⟩ => ⟨mem,u,hu,v,hv,h.symm⟩,
    fun ⟨mem,u,hu,v,hv,h⟩ => ⟨mem,u,hu,v,hv,h.symm⟩⟩

def sums (pool : Pool) (init : Word) (tables : List Pool) : Pool := tables.foldr (joinWords pool) [init]

theorem reach_length {rows : Equations} {allowed : State → Word → Prop}
    (width : ∀ p w, allowed p w → w.length = rows.length) {ps : List State} {w : Word}
    (reachable : Reach rows allowed ps w) : w.length = rows.length := by
  induction ps generalizing w with
  | nil =>
    have eq : w = zero rows := reachable
    simp [eq,zero]
  | cons p rest ih =>
    obtain ⟨u,v,head,tail,rfl⟩ := reachable
    exact addWord_length (width _ _ head) (ih tail)

theorem reach_mono (rows : Equations) {lower upper : State → Word → Prop}
    (subset : ∀ p w, lower p w → upper p w) (ps : List State) (w : Word) :
    Reach rows lower ps w → Reach rows upper ps w := by
  induction ps generalizing w with
  | nil => exact id
  | cons p rest ih =>
    rintro ⟨u,v,head,tail,eq⟩
    exact ⟨u,v,subset _ _ head,ih v tail,eq⟩

theorem sums_exact (rows : Equations) (make : State → Pool)
    (width : ∀ p w, w ∈ make p → w.length = rows.length) (ps : List State) (w : Word) :
    w ∈ sums (words rows.length) (zero rows) (ps.map make) ↔ Reach rows (fun p u => u ∈ make p) ps w := by
  induction ps generalizing w with
  | nil => simp [sums,Reach]
  | cons p rest ih =>
    change w ∈ joinWords (words rows.length) (make p) (sums (words rows.length) (zero rows) (rest.map make)) ↔ _
    rw [joinWords_mem]
    constructor
    · rintro ⟨_,u,head,v,tail,eq⟩
      exact ⟨u,v,head,(ih v).mp tail,eq⟩
    · intro all
      have valid := reach_length width all
      obtain ⟨u,v,head,tail,eq⟩ := all
      exact ⟨words_exact.mpr valid,u,head,v,(ih v).mpr tail,eq⟩

def conditioned (rows : Equations) (p : State) (w : Word) : State :=
  Separator.withPins p (Separator.leftPins p.2.vars rows w)

theorem conditioned_exact (rows : Equations) (p : State) (w : Word) (width : w.length = rows.length) :
    Satisfiable (conditioned rows p w) ↔ Local rows p w := by
  apply exists_congr
  intro a
  simp only [conditioned,Separator.withPins,AffineUnitPropagation.Holds,holds_append,
    Separator.leftPins_exact _ _ _ _ width,signature]
  tauto

def checkLocal (rows : Equations) (p : State) (w : Word) : Option Bool :=
  let q := conditioned rows p w
  (finishOne q).orElse (fun _ => PairEnvelope.solve q)

theorem checkLocal_exact {rows : Equations} {p : State} {w : Word} {b : Bool} (width : w.length = rows.length)
    (hit : checkLocal rows p w = some b) : b = true ↔ Local rows p w := by
  have safe : b = true ↔ Satisfiable (conditioned rows p w) := by
    cases h : finishOne (conditioned rows p w) with
    | none => exact PairEnvelope.solve_exact (by simpa only [checkLocal,h,Option.orElse_none] using hit)
    | some value => exact finishOne_exact (by simpa only [checkLocal,h,Option.orElse_some] using hit)
  exact safe.trans (conditioned_exact rows p w width)

theorem checkLocal_answers {rows : Equations} {p : State} (small : p.2.length ≤ 1) (w : Word) :
    (checkLocal rows p w).isSome = true := by
  change (conditioned rows p w).2.length ≤ 1 at small
  simp only [checkLocal,finishOne,ite_eq_left small,Option.orElse_some,Option.isSome_some]

abbrev Report := List (Word × Option Bool)

def cell (rows : Equations) (p : State) (pool : Pool) : Report :=
  pool.map fun w => (w,checkLocal rows p w)

def down (r : Report) : Pool := (r.filter fun s => s.2 == some true).map Prod.fst

def up (r : Report) : Pool := (r.filter fun s => s.2 != some false).map Prod.fst

theorem down_cell {rows : Equations} {p : State} {picks : Pool} {w : Word} :
    w ∈ down (cell rows p picks) ↔ w ∈ picks ∧ checkLocal rows p w = some true := by
  simp only [down,cell,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨s,⟨⟨c,mem,rfl⟩,verdict⟩,rfl⟩
    exact ⟨mem,verdict⟩
  · exact fun ⟨mem,verdict⟩ => ⟨(w,checkLocal rows p w),⟨⟨w,mem,rfl⟩,verdict⟩,rfl⟩

theorem up_cell {rows : Equations} {p : State} {picks : Pool} {w : Word} :
    w ∈ up (cell rows p picks) ↔ w ∈ picks ∧ checkLocal rows p w ≠ some false := by
  simp only [up,cell,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨s,⟨⟨c,mem,rfl⟩,verdict⟩,rfl⟩
    exact ⟨mem,verdict⟩
  · exact fun ⟨mem,verdict⟩ => ⟨(w,checkLocal rows p w),⟨⟨w,mem,rfl⟩,verdict⟩,rfl⟩

theorem local_width {rows : Equations} {p : State} {w : Word} (model : Local rows p w) : w.length = rows.length := by
  obtain ⟨a,_,rfl⟩ := model
  exact signature_length ..

theorem local_between (rows : Equations) (p : State) (w : Word) :
    (w ∈ down (cell rows p (words rows.length)) → Local rows p w) ∧
    (Local rows p w → w ∈ up (cell rows p (words rows.length))) := by
  rw [down_cell,up_cell]
  constructor
  · rintro ⟨mem,reply⟩
    exact (checkLocal_exact (words_exact.mp mem) reply).mp rfl
  · intro on
    have width := local_width on
    exact ⟨words_exact.mpr width,fun reply => Bool.false_ne_true ((checkLocal_exact width reply).mpr on)⟩

def choice (wanted : Word) (lower upper : Pool) : Option Bool :=
  if lower.contains wanted then some true else if upper.contains wanted then none else some false

def run (p : (Equations × Pool) × List Report) : Option Bool :=
  let (rows,pool,reports) := (p.1.1,p.1.2,p.2)
  choice (target rows) (sums pool (zero rows) (reports.map down)) (sums pool (zero rows) (reports.map up))

abbrev Plan := Equations × List State

def makePlan (q : State) : Plan :=
  let ps := projectBoards q.1 (parts q.2)
  (bridge q.1 ps,ps)

def candidates (cap : Nat) (rs : Equations) : Pool := (wordTable cap).getD rs.length []

theorem candidates_exact (cap : Nat) {rs : Equations} (small : rs.length ≤ cap) :
    candidates cap rs = words rs.length := by
  have h : rs.length < cap + 1 := Nat.lt_succ_of_le small
  simp [candidates,wordTable,List.getD_eq_getElem?_getD,h]

def inspect (cap : Nat) (p : Plan) : Option Bool :=
  if p.1.length ≤ cap then
    let pool := candidates cap p.1
    run ((p.1,pool),p.2.map fun block => cell p.1 block pool)
  else none

theorem sums_bounds (rs : Equations) (ps : List State) (w : Word) :
    (w ∈ sums (words rs.length) (zero rs) ((ps.map (fun p => cell rs p (words rs.length))).map down) →
      Reach rs (Local rs) ps w) ∧
    (Reach rs (Local rs) ps w →
      w ∈ sums (words rs.length) (zero rs) ((ps.map (fun p => cell rs p (words rs.length))).map up)) := by
  simp only [List.map_map,Function.comp_def]
  rw [sums_exact rs _ (fun p v h => words_exact.mp (down_cell.mp h).1),
    sums_exact rs _ (fun p v h => words_exact.mp (up_cell.mp h).1)]
  exact ⟨reach_mono rs (fun p u => (local_between rs p u).1) ps w,
    reach_mono rs (fun p u => (local_between rs p u).2) ps w⟩

theorem inspect_exact {cap : Nat} {p : Plan} {b : Bool} (hit : inspect cap p = some b) :
    b = true ↔ Reach p.1 (Local p.1) p.2 (target p.1) := by
  unfold inspect at hit
  split at hit
  · rename_i small
    simp only [candidates_exact cap small,run,choice] at hit
    split at hit
    · rename_i sure
      obtain rfl := Option.some.inj hit
      exact ⟨fun _ => (sums_bounds p.1 p.2 _).1 (List.contains_iff_mem.mp sure),fun _ => rfl⟩
    · split at hit
      · contradiction
      · rename_i absent
        obtain rfl := Option.some.inj hit
        exact ⟨fun impossible => Bool.noConfusion impossible,fun reach =>
          (absent (List.contains_iff_mem.mpr ((sums_bounds p.1 p.2 _).2 reach))).elim⟩
  · contradiction

theorem inspect_complete (cap : Nat) (p : Plan) (small : p.1.length ≤ cap)
    (total : ∀ q ∈ p.2, ∀ w ∈ words p.1.length, (checkLocal p.1 q w).isSome = true) :
    (inspect cap p).isSome = true := by
  have agreement : ∀ q ∈ p.2, down (cell p.1 q (words p.1.length)) = up (cell p.1 q (words p.1.length)) := by
    intro q hq
    unfold down up
    congr 1
    apply List.filter_congr
    intro t ht
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp ht
    have live := total q hq w mem
    cases reply : checkLocal p.1 q w with
    | none => simp [reply] at live
    | some v => cases v <;> simp
  have same : (p.2.map fun q => down (cell p.1 q (words p.1.length))) =
      (p.2.map fun q => up (cell p.1 q (words p.1.length))) := List.map_congr_left agreement
  simp only [inspect,ite_eq_left small,candidates_exact cap small,run,choice,List.map_map,Function.comp_def,same]
  split <;> simp_all

theorem inspect_single (cap : Nat) (p : Plan) (small : p.1.length ≤ cap)
    (single : ∀ q ∈ p.2, q.2.length ≤ 1) : (inspect cap p).isSome = true :=
  inspect_complete cap p small fun q hq w _ => checkLocal_answers (single q hq) w

def direct (cap : Nat) (q : State) : Option Bool := inspect cap (makePlan (trim q))

theorem trim_covers_live (q : State) : Support.Local (trim q).2.vars (trim q).1 := by
  intro e he v hv
  have retain := trim_no_hidden (q := q) (List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))
  have within := trim_scoped (Envelope.input_scoped q)
  have source := within.1 e he hv
  rcases List.mem_append.mp source with prev | here
  · by_contra out
    have absent : v ∉ q.2.distinctVars := fun h => out (CNF.mem_distinctVars.mp h)
    have removed : v ∈ hidden q := List.mem_filter.mpr ⟨prev,by simp [absent]⟩
    exact retain removed
  · exact CNF.mem_distinctVars.mp here

theorem direct_exact {cap : Nat} {q : State} {b : Bool} (hit : direct cap q = some b) : b = true ↔ Satisfiable q := by
  let s := trim q
  let bs := parts s.2
  have h : Support.Local (scope bs) s.1 := fun e he v hv => scope_source _ (trim_covers_live q e he hv)
  have cut := bridge_reach (parts_apart s.2) h
  have reach : b = true ↔ Reach (makePlan s).1 (Local (makePlan s).1) (makePlan s).2 (target (makePlan s).1) :=
    inspect_exact (p := makePlan s) hit
  have sat : Satisfiable (s.1,bs.flatten) ↔ Satisfiable s := by
    have perm : bs.flatten.Perm s.2 := parts_cover s.2
    apply exists_congr
    intro a
    simp only [CNF.eval_eq_true_iff,perm.mem_iff]
  have old : Satisfiable s ↔ Satisfiable q :=
    ⟨fun ⟨a,on⟩ => let ⟨w,old,_⟩ := (trim_exact q a).mp on; ⟨w,old⟩,
      fun ⟨a,on⟩ => ⟨a,(trim_exact q a).mpr ⟨a,on,fun _ _ => rfl⟩⟩⟩
  exact reach.trans (cut.trans (sat.trans old))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome
