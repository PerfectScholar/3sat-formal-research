import ResidualAffineHallDemandsNative

/-! Share affine demands and their capacity labels while closing conditional exclusions. -/
namespace CanonicalResidual.AffineHallDemands.PairFeedback

open Cslib.Logic.PL Cslib.Complexity PhaseJoin ProjectionWidth SemanticSupport BinaryTorsoPath
open AffineClauseVolume (Satisfiable deny deny_exact)
open PinSummary.ExteriorScope
open ChoicePair (options offer_mem)
open ChoiceMatching (Tag Matchable)
open BoundaryStates (Fits)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation (binaryFrame binary_frame_keeps)

set_option maxHeartbeats 1300000

abbrev Plan := (CNF Nat × CNF Nat) × List Tag
abbrev Stage := Plan × CNF Nat

def tagged (table rows : CNF Nat) : List Tag :=
  let ts := ChoiceMatching.tags table (options rows.zipIdx)
  ts.map (relabel (keepLabels table ts))

def pins (r : Clause Nat) : Clause Nat := r.map Unate.flip

def chooseLive (table : CNF Nat) (fixed : Clause Nat) (t : Tag) : Bool :=
  !BinaryAffine.blocked table (t.1.2 :: fixed)

def allowed (p : Plan) (r : Clause Nat) : ChoiceMatching.Lists :=
  ChoiceMatching.lists (p.2.filter (chooseLive p.1.1 (pins r))) p.1.2.zipIdx

def rejects (p : Plan) (r : Clause Nat) : Bool :=
  BinaryAffine.blocked p.1.1 (pins r) || !ChoiceMatching.decideMatch (allowed p r)

def useful (table : CNF Nat) (r : Clause Nat) : Bool :=
  !r.isEmpty && r.all (fun l => !l.2) && !BinaryAffine.blocked table (pins r)

def stage (table rows : CNF Nat) : Stage :=
  (((table,rows),tagged table rows),(BinaryCoreSummary.catalog rows.distinctVars).filter (useful table))

def extend (p : Plan) (added : CNF Nat) : Plan := ((p.1.1 ++ added,p.1.2),p.2)

def tick (p : Stage) (known : CNF Nat) : CNF Nat :=
  let active := extend p.1 known
  p.2.filter fun r => known.contains r || rejects active r

def run (p : Stage) (n : Nat) : CNF Nat := (tick p)^[n] []

def close (p : Stage) : CNF Nat := run p p.2.length

def refutesStage (p : Stage) : Bool := rejects (extend p.1 (close p)) []

theorem model_unblocked {table : CNF Nat} {fixed : Clause Nat} {a : Nat → Bool}
    (model : table.eval a = true) (values : Fits a fixed) : BinaryAffine.blocked table fixed = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨r,used,all⟩ := List.any_eq_true.mp bad
  have no := (BinaryAffine.pins_miss r a).mp (by
    intro l seen
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp seen
    exact values _ (List.contains_iff_mem.mp (List.all_eq_true.mp all k hk)))
  exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp model r used))

theorem model_gives_pinned_matching (base rows added : CNF Nat) (r : Clause Nat) (a : Nat → Bool)
    (valid : (base ++ added).eval a = true) (needed : rows.eval a = true) (fixed : Fits a (pins r)) :
    Matchable (allowed (extend ((base,rows),tagged base rows) added) r) := by
  let ds := rows.zipIdx
  let ss := options ds
  let ts := ChoiceMatching.tags base ss
  let good := keepLabels base ts
  let active := (ts.map (relabel good)).filter (chooseLive (base ++ added) (pins r))
  change Matchable (ChoiceMatching.lists active ds)
  have size : (ChoiceMatching.lists active ds).length = rows.length := by simp [ds,ChoiceMatching.lists]
  have picks (i : Fin rows.length) : ∃ l ∈ rows[i.val],a l.1 = l.2 :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp needed _ (List.getElem_mem i.isLt))
  classical
  let lit (i : Fin rows.length) := Classical.choose (picks i)
  have yes (i : Fin rows.length) : lit i ∈ rows[i.val] ∧ a (lit i).1 = (lit i).2 := Classical.choose_spec (picks i)
  let tag (i : Fin rows.length) : Tag := ((i.val,lit i),ChoiceMatching.label base ss (i.val,lit i))
  have listed (i : Fin rows.length) : tag i ∈ ts :=
    List.mem_map_of_mem (offer_mem (ChoiceMatching.at_zip rows i) (yes i).1)
  have original : base.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    exact fun c hc => (CNF.eval_eq_true_iff ..).mp valid c (List.mem_append_left _ hc)
  let select (i : Fin (ChoiceMatching.lists active ds).length) := (relabel good (tag (Fin.cast size i))).2
  refine ⟨select,?_,?_⟩
  · intro i j same
    by_contra different
    let l := Fin.cast size i
    let m := Fin.cast size j
    have apart : (tag l).1.1 ≠ (tag m).1.1 := fun eq => different (Fin.ext eq)
    have off := collision_sound base ts (listed l) (listed m) apart same
    have consistent : Fits a [lit l,lit m] := by
      intro k hk
      rcases List.mem_pair.mp hk with eq | eq
      · exact eq.symm ▸ (yes l).2
      · exact eq.symm ▸ (yes m).2
    have on : ChoicePath.compatible base (lit l) (lit m) = true := by
      simp only [ChoicePath.compatible,model_unblocked original consistent,Bool.not_false]
    exact Bool.false_ne_true (off.symm.trans on)
  · intro i
    let j := Fin.cast size i
    have row : (ChoiceMatching.lists active ds)[i.val] = ChoiceMatching.rowColors active (rows[j.val],j.val) := by
      simp only [ChoiceMatching.lists,List.getElem_map,ds,List.getElem_zipIdx,Nat.zero_add]
      rfl
    rw [row]
    have pinholds : Fits a (lit j :: pins r) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | other
      · exact (yes j).2
      · exact fixed _ other
    have live : relabel good (tag j) ∈ active := List.mem_filter.mpr
      ⟨List.mem_map_of_mem (listed j),by
        change !BinaryAffine.blocked (base ++ added) (lit j :: pins r) = true
        rw [model_unblocked valid pinholds]; rfl⟩
    exact List.mem_map.mpr ⟨relabel good (tag j),List.mem_filter.mpr ⟨live,by simp [relabel,tag]⟩,rfl⟩

theorem rejects_sound (base rows added : CNF Nat) (r : Clause Nat) {a : Nat → Bool}
    (valid : (base ++ added).eval a = true) (needed : rows.eval a = true)
    (bad : rejects (extend ((base,rows),tagged base rows) added) r = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  have fixed : Fits a (pins r) := (BinaryAffine.pins_miss r a).mpr off
  have possible : BinaryAffine.blocked (base ++ added) (pins r) = false := model_unblocked valid fixed
  have yes := (ChoiceMatching.decideMatch_exact _).mpr (model_gives_pinned_matching base rows added r a valid needed fixed)
  change (BinaryAffine.blocked (base ++ added) (pins r) ||
    !ChoiceMatching.decideMatch (allowed (extend ((base,rows),tagged base rows) added) r)) = true at bad
  simp [possible,yes] at bad

private theorem blocked_mono {table more : CNF Nat} (sub : table ⊆ more) (fixed : Clause Nat)
    (bad : BinaryAffine.blocked table fixed = true) : BinaryAffine.blocked more fixed = true := by
  obtain ⟨r,used,all⟩ := List.any_eq_true.mp bad
  exact List.any_eq_true.mpr ⟨r,sub used,all⟩

private theorem matching_mono {live more : List Tag} (sub : live ⊆ more) (rows : CNF Nat)
    (yes : Matchable (ChoiceMatching.lists live rows.zipIdx)) : Matchable (ChoiceMatching.lists more rows.zipIdx) := by
  have size : (ChoiceMatching.lists more rows.zipIdx).length = (ChoiceMatching.lists live rows.zipIdx).length := by
    simp [ChoiceMatching.lists]
  obtain ⟨pick,unique,used⟩ := yes
  refine ⟨fun i => pick (Fin.cast size i),?_,?_⟩
  · intro i j eq
    have same := congrArg Fin.val (unique eq)
    exact Fin.ext same
  · intro i
    have source := used (Fin.cast size i)
    simp only [ChoiceMatching.lists,List.getElem_map,ChoiceMatching.rowColors,List.mem_map,List.mem_filter] at source ⊢
    obtain ⟨t,⟨chosen,onRow⟩,same⟩ := source
    exact ⟨t,⟨sub chosen,onRow⟩,same⟩

theorem rejects_mono (p : Plan) {known more : CNF Nat} (sub : known ⊆ more) (r : Clause Nat)
    (bad : rejects (extend p known) r = true) : rejects (extend p more) r = true := by
  have table : p.1.1 ++ known ⊆ p.1.1 ++ more := by
    intro c used
    rcases List.mem_append.mp used with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (sub new)
  rcases Bool.or_eq_true_iff.mp bad with blocked | noMatch
  · exact Bool.or_eq_true_iff.mpr (.inl (blocked_mono table _ blocked))
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [Bool.not_eq_true'] at noMatch ⊢
    apply Bool.eq_false_iff.mpr
    intro yes
    have cuts : (p.2.filter (chooseLive (p.1.1 ++ more) (pins r))) ⊆
        (p.2.filter (chooseLive (p.1.1 ++ known) (pins r))) := by
      intro t ht
      obtain ⟨inTags,live⟩ := List.mem_filter.mp ht
      refine List.mem_filter.mpr ⟨inTags,?_⟩
      rw [chooseLive,Bool.not_eq_true'] at live ⊢
      exact Bool.eq_false_iff.mpr fun off => Bool.false_ne_true
        (live.symm.trans (blocked_mono table _ off))
    have evidence := matching_mono cuts p.1.2 ((ChoiceMatching.decideMatch_exact _).mp yes)
    exact Bool.false_ne_true (noMatch.symm.trans ((ChoiceMatching.decideMatch_exact _).mpr evidence))

theorem tick_sublist (p : Stage) (known : CNF Nat) : (tick p known).Sublist p.2 := List.filter_sublist

theorem run_sublist (p : Stage) (n : Nat) : (run p n).Sublist p.2 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n => rw [run,Function.iterate_succ_apply']; exact tick_sublist _ _

theorem tick_carries {p : Stage} {known : CNF Nat} (sub : known.Sublist p.2) : known.Sublist (tick p known) := by
  apply List.sublist_filter_iff.mpr
  exact ⟨known,sub,(List.filter_eq_self.mpr fun _ used =>
    Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))).symm⟩

theorem run_grows (p : Stage) {n m : Nat} (le : n ≤ m) : (run p n).Sublist (run p m) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step j _ prev =>
    apply prev.trans
    change (run p j).Sublist ((tick p)^[j+1] [])
    rw [Function.iterate_succ_apply']
    exact tick_carries (run_sublist p j)

private theorem done_after (p : Stage) (n : Nat) (known : CNF Nat) (sub : known.Sublist p.2)
    (bound : p.2.length ≤ known.length + n) : tick p ((tick p)^[n] known) = (tick p)^[n] known := by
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

theorem close_fixed (p : Stage) : tick p (close p) = close p :=
  done_after p p.2.length [] (List.nil_sublist _) (by simp)

theorem pool_size (table rows : CNF Nat) :
    let n := rows.distinctVars.length
    (stage table rows).2.length ≤ 1 + 2*n + 4*n^2 := by
  dsimp
  rw [← BinaryCoreSummary.catalog_length rows.distinctVars]
  exact List.length_filter_le _ _

theorem refutes_of_round (p : Stage) {n : Nat} (within : n ≤ p.2.length)
    (bad : rejects (extend p.1 (run p n)) [] = true) : refutesStage p = true :=
  rejects_mono p.1 (run_grows p within).subset [] bad

theorem round_learns (p : Stage) (n : Nat) {r : Clause Nat} (inPool : r ∈ p.2)
    (bad : rejects (extend p.1 (run p n)) r = true) : r ∈ run p (n+1) := by
  rw [run,Function.iterate_succ_apply']
  exact List.mem_filter.mpr ⟨inPool,Bool.or_eq_true_iff.mpr (.inr bad)⟩

theorem closure_sound (table rows : CNF Nat) (n : Nat) {a : Nat → Bool}
    (valid : table.eval a = true) (needed : rows.eval a = true) : (run (stage table rows) n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n prev =>
    let known := run (stage table rows) n
    have both : (table ++ known).eval a = true := by rw [CNF.eval_append,valid,prev]; rfl
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    rw [run,Function.iterate_succ_apply'] at used
    change r ∈ tick (stage table rows) known at used
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp used).2 with old | new
    · exact (CNF.eval_eq_true_iff ..).mp prev r (List.contains_iff_mem.mp old)
    · exact rejects_sound table rows known r both needed new

theorem refutes_stage_sound (table rows : CNF Nat) (bad : refutesStage (stage table rows) = true) :
    ¬ ∃ a,table.eval a = true ∧ rows.eval a = true := by
  rintro ⟨a,model,needed⟩
  have learned : (close (stage table rows)).eval a = true := closure_sound table rows _ model needed
  have valid : (table ++ close (stage table rows)).eval a = true := by rw [CNF.eval_append,model,learned]; rfl
  exact Bool.false_ne_true (rejects_sound table rows _ [] valid needed bad)

def refutesWith (p : Cache) (r : Clause Nat) : Bool :=
  refutesStage (stage p.2.2 (demands (projected p r)))

theorem refutes_with_sound (s : Mixed) {r : Clause Nat} (bad : refutesWith (prepare s) r = true)
    {a : Nat → Bool} (board : s.1.Holds a) (frame : (binaryFrame s).eval a = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  have rows : (s.1 ++ deny r).Holds a :=
    (AffineRelativeBasis.holds_append ..).mpr ⟨board,(deny_exact r a).mpr off⟩
  have inProjection : (projected (prepare s) r).Holds a :=
    (AffineRows.project_exact _ _ a).mpr ⟨a,fun _ _ => rfl,rows⟩
  exact refutes_stage_sound _ _ bad ⟨a,
    table_sound (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) frame,demand_sound _ inProjection⟩

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  if refutesWith (prepare s) [] then some false else AffineHallDemands.attempt rank cap held width s

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  simp only [attempt] at hit
  split at hit
  · rename_i bad
    obtain rfl := Option.some.inj hit
    exact iff_of_false Bool.false_ne_true (by
      rintro ⟨a,board,ordinary⟩
      exact Bool.false_ne_true (refutes_with_sound s (r := []) bad board (binary_frame_keeps ⟨board,ordinary⟩)))
  · exact AffineHallDemands.attempt_exact hit

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width (Raw.decode f)).orElse fun _ => AffineHallDemands.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact AffineHallDemands.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : AffineHallDemands.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt rank cap held width (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (AffineHallDemands.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.AffineHallDemands.PairFeedback
