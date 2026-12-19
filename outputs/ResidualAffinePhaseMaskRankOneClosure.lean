import ResidualAffinePhaseMaskPlaneSolver
import ResidualAffineFrameRankOne
import ResidualAffineUnitPropagation

/-! Saturate a mixed board by every clause that becomes affine relative to
the current board. The pointwise meaning and the resulting affine core are
independent of the presentation of the clauses. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Satisfiable deny deny_exact)
open AffineRelativeBasis (holds_append)

def Local (F : Equations) (c : Row) : Prop :=
  ∃ e : Eqn, ∀ a : Assignment, F.Holds a → (e.Holds a ↔ c.eval a = true)

def inspect (p : Equations × Row) : Option Eqn :=
  let D := deny p.2
  if XORSAT.solve (D ++ p.1) then
    (AffineFrameRankOne.one (p.1,D)).map AffineWidthTwo.negate
  else some ⟨[],false⟩

theorem inspect_exact {F : Equations} {c : Row} {e : Eqn} (hit : inspect (F,c) = some e)
    {a : Assignment} (board : F.Holds a) : e.Holds a ↔ c.eval a = true := by
  cases live : XORSAT.solve (deny c ++ F) with
  | false =>
    have same : (⟨[],false⟩ : Eqn) = e := by simpa [inspect,live] using hit
    subst e
    have yes : c.eval a = true := by
      cases value : c.eval a with
      | true => rfl
      | false =>
        have h := (XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append ..).mpr
          ⟨(deny_exact c a).mpr value,board⟩⟩
        exact (Bool.false_ne_true (live.symm.trans h)).elim
    simp [AffineEquation.Holds,Bool.zero_eq_false,yes]
  | true =>
    cases result : AffineFrameRankOne.one (F,deny c) with
    | none => simp [inspect,live,result] at hit
    | some r =>
      have same : AffineWidthTwo.negate r = e := by simpa [inspect,live,result] using hit
      subst e
      rw [AffineWidthTwo.negate_exact,← (AffineFrameRankOne.one_spec result).2 a board,deny_exact]
      cases c.eval a <;> decide

theorem inspect_complete {F : Equations} {c : Row} (admissible : Local F c) :
    (inspect (F,c)).isSome = true := by
  obtain ⟨e,eq⟩ := admissible
  have rank : AffineFrameRankOne.RelativeRankAtMostOne (F,deny c) := by
    refine ⟨AffineWidthTwo.negate e,fun a ha => ?_⟩
    change (deny c).Holds a ↔ (AffineWidthTwo.negate e).Holds a
    rw [AffineWidthTwo.negate_exact,eq a ha,deny_exact]
    cases c.eval a <;> decide
  cases live : XORSAT.solve (deny c ++ F) with
  | false => simp [inspect,live]
  | true =>
    have found := AffineFrameRankOne.one_complete ((XORSAT.solve_eq_true_iff _).mp live) rank
    simpa [inspect,live] using found

theorem inspect_recognizes (F : Equations) (c : Row) : (inspect (F,c)).isSome = true ↔ Local F c := by
  refine ⟨fun found => ?_,inspect_complete⟩
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp found
  exact ⟨e,fun _ board => inspect_exact he board⟩

theorem inspect_none_rank {F : Equations} {c : Row} (miss : inspect (F,c) = none) :
    XORSAT.Satisfiable (deny c ++ F) ∧ 2 ≤ (AffineRelativeBasis.select F (deny c)).length := by
  have live : XORSAT.solve (deny c ++ F) = true := by
    cases h : XORSAT.solve (deny c ++ F)
    · simp [inspect,h] at miss
    · rfl
  have status := (XORSAT.solve_eq_true_iff _).mp live
  refine ⟨status,?_⟩
  by_contra tooSmall
  have fit : (AffineRelativeBasis.select F (deny c)).length ≤ 1 := by omega
  let rows := AffineRelativeBasis.select F (deny c)
  have exactness := AffineRelativeBasis.select_exact F (deny c)
  have rank : AffineFrameRankOne.RelativeRankAtMostOne (F,deny c) := by
    change rows.length ≤ 1 at fit
    change AffineRelativeBasis.Presents F (deny c) rows at exactness
    rcases rows with _ | ⟨e,_ | ⟨r,rs⟩⟩
    · exact ⟨⟨[],false⟩,fun a h => by
        simpa [AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false] using (exactness a h).symm⟩
    · exact ⟨e,fun a h => by simpa [AffineSystem.Holds] using (exactness a h).symm⟩
    · simp at fit
  have yes := AffineFrameRankOne.one_complete status rank
  cases result : AffineFrameRankOne.one (F,deny c) with
  | none => simp [result] at yes
  | some e => simp [inspect,live,result] at miss

def tagged (q : Query) : List (Row × Option Eqn) :=
  q.2.map fun c => (c,inspect (q.1,c))

def extracted (ts : List (Row × Option Eqn)) : Equations :=
  ts.flatMap fun p => p.2.elim [] (fun e => [e])

def pending (ts : List (Row × Option Eqn)) : CNF Nat :=
  (ts.filter fun p => p.2.isNone).map Prod.fst

def step (q : Query) : Query :=
  let ts := tagged q
  (extracted ts ++ q.1,pending ts)

theorem extracted_mem {q : Query} {e : Eqn} :
    e ∈ extracted (tagged q) ↔ ∃ c ∈ q.2, inspect (q.1,c) = some e := by
  simp only [extracted,tagged,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨c,hr,rfl⟩ := List.mem_map.mp hp
    cases r : inspect (q.1,c) with
    | none => simp [r] at he
    | some v =>
      have eq : e = v := by simpa [r] using he
      exact ⟨c,hr,r.trans (congrArg some eq.symm)⟩
  · rintro ⟨c,hr,h⟩
    exact ⟨_,List.mem_map_of_mem hr,by simp [h]⟩

theorem pending_mem {q : Query} {c : Row} :
    c ∈ (step q).2 ↔ c ∈ q.2 ∧ inspect (q.1,c) = none := by
  simp [step,pending,tagged,List.filter_map]

theorem step_sublist (q : Query) : (step q).2.Sublist q.2 := by
  simp only [step,pending,tagged,List.filter_map,List.map_map]
  change ((q.2.filter fun c => (inspect (q.1,c)).isNone).map id).Sublist q.2
  rw [List.map_id]
  exact List.filter_sublist

theorem step_board {q : Query} {a : Assignment} (h : (step q).1.Holds a) : q.1.Holds a :=
  ((holds_append ..).mp h).2

theorem step_removed {q : Query} {a : Assignment} (h : (step q).1.Holds a)
    {c : Row} (hc : c ∈ q.2) (gone : c ∉ (step q).2) : c.eval a = true := by
  cases eq : inspect (q.1,c) with
  | none => exact (gone (pending_mem.mpr ⟨hc,eq⟩)).elim
  | some e =>
    exact (inspect_exact eq (step_board h)).mp (((holds_append ..).mp h).1 _
      (extracted_mem.mpr ⟨c,hc,eq⟩))

theorem step_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (step q) a ↔ AffineUnitPropagation.Holds q a := by
  constructor
  · rintro ⟨board,rest⟩
    refine ⟨step_board board,(CNF.eval_eq_true_iff ..).mpr fun c hc => ?_⟩
    by_cases kept : c ∈ (step q).2
    · exact (CNF.eval_eq_true_iff ..).mp rest c kept
    · exact step_removed board hc kept
  · rintro ⟨board,all⟩
    refine ⟨(holds_append ..).mpr ⟨?_,board⟩,(CNF.eval_eq_true_iff ..).mpr fun c kept =>
      (CNF.eval_eq_true_iff ..).mp all c (pending_mem.mp kept).1⟩
    intro e he
    obtain ⟨c,hc,eq⟩ := extracted_mem.mp he
    exact (inspect_exact eq board).mpr ((CNF.eval_eq_true_iff ..).mp all c hc)

theorem total_length (q : Query) : (step q).1.length + (step q).2.length = q.1.length + q.2.length := by
  have split (ts : List (Row × Option Eqn)) : (extracted ts).length + (pending ts).length = ts.length := by
    induction ts with
    | nil => rfl
    | cons head rest ih =>
      obtain ⟨c,mark⟩ := head
      cases mark <;> simp [extracted,pending] at ih ⊢ <;> omega
  have count := split (tagged q)
  rw [show (tagged q).length = q.2.length by simp [tagged]] at count
  change (extracted (tagged q) ++ q.1).length + (pending (tagged q)).length = _
  rw [List.length_append]
  omega

theorem no_change_iff (q : Query) : step q = q ↔ ∀ c ∈ q.2, inspect (q.1,c) = none := by
  constructor
  · intro fix c hc
    exact (pending_mem.mp (fix.symm ▸ hc)).2
  · intro absent
    have none : extracted (tagged q) = [] := List.eq_nil_iff_forall_not_mem.mpr fun e h => by
      obtain ⟨c,hc,got⟩ := extracted_mem.mp h
      rw [absent c hc] at got
      cases got
    have same : (step q).2 = q.2 := by
      simp only [step,pending,tagged,List.filter_map]
      rw [List.filter_eq_self.mpr (fun c hc => by simp [absent c hc])]
      rw [List.map_map]
      exact List.map_id _
    exact Prod.ext (by simp [step,none]) same

theorem step_decreases {q : Query} (changed : step q ≠ q) : (step q).2.length < q.2.length := by
  by_contra bad
  have sub := step_sublist q
  have same := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt bad))
  exact changed ((no_change_iff q).mpr fun c hc => (pending_mem.mp (same.symm ▸ hc)).2)

def close (q : Query) : Query := step^[q.2.length] q

theorem iterate_exact (q : Query) (a : Assignment) (i : Nat) :
    AffineUnitPropagation.Holds (step^[i] q) a ↔ AffineUnitPropagation.Holds q a := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]

theorem close_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (close q) a ↔ AffineUnitPropagation.Holds q a := iterate_exact q a _

private theorem fixed_after (q : Query) (i : Nat) (cap : q.2.length ≤ i) : step (step^[i] q) = step^[i] q := by
  induction i generalizing q with
  | zero =>
    change step q = q
    by_contra moved
    have short := step_decreases moved
    omega
  | succ i ih =>
    by_cases fixed : step q = q
    · simpa [Function.iterate_fixed fixed] using fixed
    · rw [Function.iterate_succ_apply]
      have short := step_decreases fixed
      exact ih _ (by omega)

theorem close_fixed (q : Query) : step (close q) = close q := fixed_after q _ le_rfl

theorem close_residual_rank (q : Query) {c : Row} (hc : c ∈ (close q).2) :
    XORSAT.Satisfiable (deny c ++ (close q).1) ∧
      2 ≤ (AffineRelativeBasis.select (close q).1 (deny c)).length :=
  inspect_none_rank ((no_change_iff _).mp (close_fixed q) c hc)

private theorem inspect_scope {F : Equations} {c : Row} {e : Eqn} (hit : inspect (F,c) = some e) :
    e.vars = [] ∨ ∃ l ∈ c, e = AffineClauseLearning.pin l := by
  change (if XORSAT.solve (deny c ++ F) then (AffineFrameRankOne.one (F,deny c)).map AffineWidthTwo.negate
    else some ⟨[],false⟩) = some e at hit
  split at hit
  · cases eq : AffineFrameRankOne.one (F,deny c) with
    | none => simp [eq] at hit
    | some r =>
      have eEq : AffineWidthTwo.negate r = e := by simpa [eq] using hit
      subst e
      rcases (AffineFrameRankOne.one_spec eq).1 with zero | orig
      · exact Or.inl zero
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp orig
        exact Or.inr ⟨l,hl,by simp [AffineWidthTwo.negate,AffineClauseLearning.pin,AffineClauseVolume.opposite]⟩
  · obtain rfl := Option.some.inj hit
    exact Or.inl rfl

def pool (f : CNF Nat) : Equations := ⟨[],false⟩ :: AffineUnitPropagation.available f

theorem pool_mono {f g : CNF Nat} (sub : f ⊆ g) : pool f ⊆ pool g := by
  intro e he
  rcases List.mem_cons.mp he with rfl | later
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (AffineUnitPropagation.available_mono sub later)

theorem extracted_scope (q : Query) : extracted (tagged q) ⊆ pool q.2 := by
  intro e he
  obtain ⟨c,hc,got⟩ := extracted_mem.mp he
  rcases inspect_scope got with zero | ⟨l,hl,rfl⟩
  · rcases e with ⟨ns,b⟩
    change ns = [] at zero
    subst ns
    cases b <;> simp [pool,AffineUnitPropagation.available]
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨c,hc,hl⟩)))

theorem iterate_scope (q : Query) (i : Nat) :
    (step^[i] q).1 ⊆ q.1 ++ pool q.2 ∧ (step^[i] q).2.Sublist q.2 ∧
      (step^[i] q).1.length + (step^[i] q).2.length = q.1.length + q.2.length := by
  induction i with
  | zero => exact ⟨fun _ h => List.mem_append_left _ h,List.Sublist.refl _,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_,(step_sublist _).trans ih.2.1,(total_length _).trans ih.2.2⟩
    intro e he
    rcases List.mem_append.mp he with new | old
    · exact List.mem_append_right _ (pool_mono ih.2.1.subset (extracted_scope _ new))
    · exact ih.1 old

def solve (q : Query) : Option Bool := PlaneWords.solve (close q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q :=
  (PlaneWords.solve_exact hit).trans (exists_congr (close_exact q))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i yes
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp yes)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.RankOneClosure
