import ResidualContextGroundSeparatorPairNative
import ResidualPhaseAffineProjectionNative
import ResidualHornPairNative

/-! Share boundary replies between binary learning and contraction of signed names. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient

open Cslib.Logic.PL Cslib.Complexity Finset
open PhaseJoin BinaryTorsoPath ProjectionWidth
open AffineClauseVolume (Satisfiable)
open SignedPropagationSubstitution (Substitution signedValue)
open ParityReach (Edge)

abbrev Offer := TwoCut.Pins × CNF Nat
abbrev Evidence := CNF Nat × List Edge
abbrev Table := CommonQuotient.Plan

set_option maxHeartbeats 1250000
attribute [local irreducible] Pair.observe Raw.decode Feedback.Units.attempt Pair.solveCNF

def scan (rank cap held width : Nat) (s : Mixed) : List Offer :=
  (orderedPairs (Split.candidates s)).map fun p => (p,observe rank cap held width (s,p))

def linked (p : TwoCut.Pins) (rows : CNF Nat) (flip : Bool) : Bool :=
  rows.contains (deny p (false,!flip)) && rows.contains (deny p (true,flip))

def edgesOf (offer : Offer) : List Edge :=
  ([false,true].filter (linked offer.1 offer.2)).map fun flip => (offer.1.1,offer.1.2,flip)

def summarize (offers : List Offer) : Evidence := (offers.flatMap Prod.snd,offers.flatMap edgesOf)

def evidence (rank cap held width : Nat) (s : Mixed) : Evidence := summarize (scan rank cap held width s)

theorem denials_eq (rank cap held width : Nat) (s : Mixed) :
    (evidence rank cap held width s).1 = learn rank cap held width s := by
  simp only [evidence,summarize,scan,learn,List.flatMap_map]

theorem linked_exact (p : TwoCut.Pins) (flip : Bool) (a : Nat → Bool) :
    (deny p (false,!flip)).eval a = true ∧ (deny p (true,flip)).eval a = true ↔
      (a p.1 ^^ a p.2) = flip := by
  simp only [deny_exact]
  cases flip <;> cases h : a p.1 <;> cases k : a p.2 <;> decide

theorem edges_sound {rank cap held width : Nat} {s : Mixed} {a : Nat → Bool} {e : Edge}
    (used : e ∈ (evidence rank cap held width s).2) (model : Feedback.Units.Model s a) :
    (a e.1 ^^ a e.2.1) = e.2.2 := by
  obtain ⟨offer,fromScan,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp fromScan
  obtain ⟨flip,h,rfl⟩ := List.mem_map.mp seen
  have ⟨left,right⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
  exact (linked_exact p flip a).mp ⟨observe_sound (q := (s,p)) (List.contains_iff_mem.mp left) model,
    observe_sound (q := (s,p)) (List.contains_iff_mem.mp right) model⟩

theorem edges_active {rank cap held width : Nat} {s : Mixed} {e : Edge}
    (used : e ∈ (evidence rank cap held width s).2) :
    e.1 ∈ Split.candidates s ∧ e.2.1 ∈ Split.candidates s ∧ e.1 < e.2.1 := by
  obtain ⟨offer,fromScan,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp fromScan
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp seen
  exact ordered_mem.mp hp

theorem edge_of_linked {rank cap held width : Nat} {s : Mixed} {p : TwoCut.Pins} {flip : Bool}
    (inPool : p ∈ orderedPairs (Split.candidates s))
    (proved : linked p (observe rank cap held width (s,p)) flip = true) :
    (p.1,p.2,flip) ∈ (evidence rank cap held width s).2 := by
  exact List.mem_flatMap.mpr ⟨(p,observe rank cap held width (s,p)),List.mem_map_of_mem inPool,
    List.mem_map.mpr ⟨flip,List.mem_filter.mpr ⟨by cases flip <;> simp,proved⟩,rfl⟩⟩

theorem candidate_incidence {s : Mixed} {v : Nat} :
    v ∈ Split.candidates s ↔ v ∈ (Factor.incidenceGraph s).vars := by
  rw [Split.mem_candidates]
  constructor
  · rintro (h | h)
    · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
      exact CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,b,hl⟩
    · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp h
      exact CNF.mem_vars.mpr ⟨incidenceRow e,List.mem_append_left _ (List.mem_map_of_mem he),true,
        List.mem_map_of_mem (f := fun n => (n,true)) hv⟩
  · intro h
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp h
    rcases List.mem_append.mp hr with affine | frame
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp affine
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp lit
      have same : x = v := congrArg Prod.fst eq
      exact .inr (XORSAT.mem_labels.mpr ⟨e,he,same ▸ hx⟩)
    · exact .inl (CNF.mem_vars.mpr ⟨r,frame,b,lit⟩)

def table (s : Mixed) (edges : List Edge) : Table :=
  let names := Factor.incidenceGraph s
  (Split.candidates s).map fun v => (v,HornPair.assignmentAt names edges v)

theorem table_at {s : Mixed} {edges : List Edge} {v : Nat} (live : v ∈ Split.candidates s) :
    CommonQuotient.lookup (table s edges) v = HornPair.assignmentAt (Factor.incidenceGraph s) edges v := by
  unfold CommonQuotient.lookup
  cases h : (table s edges).find? (fun e => e.1 == v) with
  | none =>
    have here : (v,HornPair.assignmentAt (Factor.incidenceGraph s) edges v) ∈ table s edges :=
      List.mem_map_of_mem live
    exact ((List.find?_eq_none.mp h) _ here (by simp)).elim
  | some e =>
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    have matchName := List.find?_some (p := fun e : Edge => e.1 == v) h
    have eq : u = v := beq_iff_eq.mp matchName
    simp [eq]

def renameRow (m : Table) (e : AffineEquation Nat) : AffineEquation Nat :=
  let tags := e.vars.map (CommonQuotient.lookup m)
  ⟨tags.map Prod.fst,e.rhs + (tags.map Prod.snd).sum⟩

private theorem signed_as_add (b k : Bool) : signedValue b k = b + k := by cases b <;> cases k <;> rfl

theorem rename_row_exact (m : Table) (e : AffineEquation Nat) (a : Nat → Bool) :
    (renameRow m e).Holds a ↔ e.Holds (SignedPropagationSubstitution.restore (CommonQuotient.lookup m) a) := by
  unfold renameRow AffineEquation.Holds SignedPropagationSubstitution.restore
  simp only [List.map_map,Function.comp_def,signed_as_add,List.sum_map_add]
  have shift (x c b : Bool) : x = c + b ↔ x + b = c := by cases x <;> cases c <;> cases b <;> decide
  exact shift _ _ _

def renameBoard (m : Table) (board : XORSAT.System) : XORSAT.System :=
  let rows := board.map (renameRow m)
  AffineRows.normalize (XORSAT.labels rows) rows

def applyTable (m : Table) (s : Mixed) : Mixed :=
  (renameBoard m s.1,HornPair.clean (SignedPropagationSubstitution.rewrite (CommonQuotient.lookup m) s.2))

theorem apply_table_exact (m : Table) (s : Mixed) (a : Nat → Bool) :
    Feedback.Units.Model (applyTable m s) a ↔
      Feedback.Units.Model s (SignedPropagationSubstitution.restore (CommonQuotient.lookup m) a) := by
  have affine : (renameBoard m s.1).Holds a ↔
      s.1.Holds (SignedPropagationSubstitution.restore (CommonQuotient.lookup m) a) := by
    rw [renameBoard,AffineRows.normalize_eval]
    simp only [AffineSystem.Holds,List.forall_mem_map,rename_row_exact]
  have ordinary : (applyTable m s).2.eval a = s.2.eval (SignedPropagationSubstitution.restore (CommonQuotient.lookup m) a) := by
    rw [applyTable,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval]
  exact and_congr affine (by rw [ordinary])

def prepare (rank cap held width : Nat) (s : Mixed) : Mixed × Table :=
  let delta := evidence rank cap held width s
  ((s.1,s.2 ++ delta.1),table s delta.2)

def run (rank cap held width : Nat) (s : Mixed) : Mixed :=
  let p := prepare rank cap held width s
  applyTable p.2 p.1

theorem run_lift (rank cap held width : Nat) (s : Mixed) (a : Nat → Bool) :
    Feedback.Units.Model (run rank cap held width s) a ↔ Feedback.Units.Model s
      (SignedPropagationSubstitution.restore (CommonQuotient.lookup (prepare rank cap held width s).2) a) := by
  rw [run,apply_table_exact]
  change Feedback.Units.Model (s.1,s.2 ++ (evidence rank cap held width s).1) _ ↔ _
  rw [denials_eq]
  exact enrich_exact rank cap held width s _

private theorem model_congr (s : Mixed) {a b : Nat → Bool}
    (same : ∀ v ∈ Split.candidates s,a v = b v) :
    Feedback.Units.Model s a ↔ Feedback.Units.Model s b := by
  have board : s.1.Holds a ↔ s.1.Holds b := by
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    have agreement : e.vars.map a = e.vars.map b := List.map_congr_left fun v hv =>
      same v (Split.mem_candidates.mpr (.inr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)))
    simp only [AffineEquation.Holds,agreement]
  have frame : s.2.eval a = s.2.eval b := CNF.eval_congr fun v hv => same v (Split.mem_candidates.mpr (.inl hv))
  exact and_congr board (by rw [frame])

theorem run_sat (rank cap held width : Nat) (s : Mixed) : Satisfiable (run rank cap held width s) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,board,ordinary⟩
    exact ⟨_,(run_lift rank cap held width s a).mp ⟨board,ordinary⟩⟩
  · rintro ⟨a,board,ordinary⟩
    apply Exists.intro a
    apply (run_lift rank cap held width s a).mpr
    have same (v : Nat) (live : v ∈ Split.candidates s) :
        SignedPropagationSubstitution.restore (CommonQuotient.lookup (prepare rank cap held width s).2) a v = a v := by
      change signedValue (a (CommonQuotient.lookup (table s (evidence rank cap held width s).2) v).1)
        (CommonQuotient.lookup (table s (evidence rank cap held width s).2) v).2 = a v
      rw [table_at live]
      exact HornPair.assignmentAt_forced (candidate_incidence.mp live) (fun _ h => edges_sound h ⟨board,ordinary⟩)
    exact (model_congr s same).mpr ⟨board,ordinary⟩

private theorem learned_live {rank cap held width : Nat} {s : Mixed} {v : Nat}
    (used : v ∈ (learn rank cap held width s).vars) : v ∈ Split.candidates s := by
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp used
  obtain ⟨p,hp,offer⟩ := List.mem_flatMap.mp hr
  unfold Pair.observe Pair.emit at offer
  obtain ⟨bs,_,rfl⟩ := List.mem_map.mp offer
  have ⟨left,right,_⟩ := ordered_mem.mp hp
  rcases (by simpa only [deny,List.mem_cons,List.not_mem_nil,or_false] using seen :
      (v,b) = (p.1,!bs.1) ∨ (v,b) = (p.2,!bs.2)) with h | h
  · have eq : v = p.1 := congrArg Prod.fst h
    rwa [eq]
  · have eq : v = p.2 := congrArg Prod.fst h
    rwa [eq]

theorem run_names {rank cap held width : Nat} {s : Mixed} {v : Nat}
    (used : v ∈ Split.candidates (run rank cap held width s)) :
    ∃ u ∈ Split.candidates s, (CommonQuotient.lookup (prepare rank cap held width s).2 u).1 = v := by
  let m := (prepare rank cap held width s).2
  let sub := CommonQuotient.lookup m
  let f := s.2 ++ (evidence rank cap held width s).1
  let board := s.1.map (renameRow m)
  change ∃ u ∈ Split.candidates s, (sub u).1 = v
  rcases Split.mem_candidates.mp used with frame | affine
  · have seen : v ∈ (HornPair.clean (SignedPropagationSubstitution.rewrite sub f)).vars := frame
    obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (HornPair.clean_names _ seen)
    obtain ⟨old,atF,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    obtain ⟨l,atRow,sign⟩ := List.mem_map.mp lit
    refine ⟨l.1,?_,congrArg Prod.fst sign⟩
    rcases List.mem_append.mp atF with h | h
    · exact Split.mem_candidates.mpr (.inl (CNF.mem_vars.mpr ⟨old,h,l.2,atRow⟩))
    · have live : l.1 ∈ (evidence rank cap held width s).1.vars := CNF.mem_vars.mpr ⟨old,h,l.2,atRow⟩
      rw [denials_eq] at live
      exact learned_live live
  · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp affine
    have inBoard : v ∈ XORSAT.labels board := (AffineRows.normalize_board (XORSAT.labels board) board e he).subset hv
    obtain ⟨r,hr,atR⟩ := XORSAT.mem_labels.mp inBoard
    obtain ⟨old,atSource,rfl⟩ := List.mem_map.mp hr
    simp only [renameRow,List.map_map] at atR
    obtain ⟨u,localUse,eq⟩ := List.mem_map.mp atR
    exact ⟨u,Split.mem_candidates.mpr (.inr (XORSAT.mem_labels.mpr ⟨old,atSource,localUse⟩)),eq⟩

theorem run_names_subset (rank cap held width : Nat) (s : Mixed) :
    Split.candidates (run rank cap held width s) ⊆ Split.candidates s := by
  intro v used
  obtain ⟨u,live,eq⟩ := run_names used
  rw [← eq]
  change (CommonQuotient.lookup (table s (evidence rank cap held width s).2) u).1 ∈ Split.candidates s
  rw [table_at live]
  change (HornPair.pick (HornPair.relative (evidence rank cap held width s).2 u)
    (Factor.incidenceGraph s).distinctVars).getD u ∈ Split.candidates s
  cases h : HornPair.pick (HornPair.relative (evidence rank cap held width s).2 u) (Factor.incidenceGraph s).distinctVars with
  | none => exact live
  | some r => exact candidate_incidence.mpr (CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some h))

theorem run_strict {rank cap held width : Nat} {s : Mixed} {e : Edge}
    (used : e ∈ (evidence rank cap held width s).2) :
    (Split.candidates (run rank cap held width s)).length < (Split.candidates s).length := by
  let m := (prepare rank cap held width s).2
  let rep := fun v => (CommonQuotient.lookup m v).1
  let before := (Split.candidates s).toFinset
  let after := (Split.candidates (run rank cap held width s)).toFinset
  have within : after ⊆ before.image rep := by
    intro v hv
    obtain ⟨u,hu,eq⟩ := run_names (List.mem_toFinset.mp hv)
    exact Finset.mem_image.mpr ⟨u,List.mem_toFinset.mpr hu,eq⟩
  obtain ⟨u,v,b⟩ := e
  have ⟨ul,vl,ordered⟩ := edges_active used
  have shared : rep u = rep v := by
    change (CommonQuotient.lookup (table s (evidence rank cap held width s).2) u).1 =
      (CommonQuotient.lookup (table s (evidence rank cap held width s).2) v).1
    rw [table_at ul,table_at vl]
    exact HornPair.same_representative used (candidate_incidence.mp ul)
  have fewer : (before.image rep).card < before.card :=
    Nat.lt_of_le_of_ne Finset.card_image_le (fun h => Nat.ne_of_lt ordered
      ((Finset.card_image_iff.mp h) (List.mem_toFinset.mpr ul) (List.mem_toFinset.mpr vl) shared))
  have found := (Finset.card_le_card within).trans_lt fewer
  have count (t : Mixed) : (Split.candidates t).toFinset.card = (Split.candidates t).length := by
    exact List.toFinset_card_of_nodup (show (Split.candidates t).Nodup from List.nodup_dedup _)
  simpa only [after,before,count] using found

def writtenValue (vals : Clause Nat) (v : Nat) : Bool :=
  (((vals.find? fun l => l.1 == v).map Prod.snd)).getD false

def recover (m : Table) (vals : Clause Nat) : Clause Nat :=
  m.map fun e => (e.1,signedValue (writtenValue vals e.2.1) e.2.2)

theorem recover_value {s : Mixed} {edges : List Edge} {v : Nat} (live : v ∈ Split.candidates s)
    (vals : Clause Nat) : writtenValue (recover (table s edges) vals) v =
      SignedPropagationSubstitution.restore (CommonQuotient.lookup (table s edges)) (writtenValue vals) v := by
  rw [writtenValue]
  cases h : (recover (table s edges) vals).find? (fun l => l.1 == v) with
  | none =>
    let tag := HornPair.assignmentAt (Factor.incidenceGraph s) edges v
    have unit : (v,tag) ∈ table s edges := List.mem_map_of_mem live
    have has : (v,signedValue (writtenValue vals tag.1) tag.2) ∈ recover (table s edges) vals :=
      List.mem_map_of_mem unit
    exact ((List.find?_eq_none.mp h) _ has (by simp)).elim
  | some l =>
    obtain ⟨tag,listed,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp listed
    have eq : u = v := beq_iff_eq.mp (List.find?_some (p := fun l : Literal Nat => l.1 == v) h)
    change signedValue (writtenValue vals (HornPair.assignmentAt (Factor.incidenceGraph s) edges u).1)
      (HornPair.assignmentAt (Factor.incidenceGraph s) edges u).2 =
      signedValue (writtenValue vals (CommonQuotient.lookup (table s edges) v).1)
        (CommonQuotient.lookup (table s edges) v).2
    rw [table_at live,eq]

theorem recover_model (rank cap held width : Nat) (s : Mixed) (vals : Clause Nat)
    (model : Feedback.Units.Model (run rank cap held width s) (writtenValue vals)) :
    Feedback.Units.Model s (writtenValue (recover (prepare rank cap held width s).2 vals)) := by
  have lifted := (run_lift rank cap held width s (writtenValue vals)).mp model
  exact (model_congr s (fun _ live => recover_value live vals)).mpr lifted

def attempt (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Feedback.Units.attempt rank cap held width (run rank cap held width s)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (Pair.solveCNF rank cap held width f).orElse fun _ => attempt rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (h : attempt rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (Feedback.Units.attempt_exact h).trans (run_sat rank cap held width s)

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at h
  cases old : Pair.solveCNF rank cap held width f with
  | none =>
    rw [old,Option.orElse_none] at h
    exact (attempt_exact h).trans (Raw.decode_sat f)
  | some a =>
    rw [old,Option.orElse_some,Option.some.injEq] at h
    subst a
    exact Pair.solve_cnf_exact old

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (h : Pair.solveCNF rank cap held width f = some b) : solveCNF rank cap held width f = some b := by
  rw [solveCNF,h,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Quotient
