import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedFactor
import ResidualBinaryTorsoArticulation

/-! Share a mixed incidence cut before either boundary value is chosen. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)
open BinaryTorsoPath
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 850000
attribute [local irreducible] Factor.ground Factor.collect Split.combine

abbrev Query := Mixed × Nat

def graph (q : Query) : Articulation.Query := (Factor.incidenceGraph q.1,q.2)

def scopes (q : Query) : List Names := Articulation.regions (graph q)

def guard (q : Query) : Mixed :=
  (q.1.1.filter fun e => e.vars.all (· == q.2),Articulation.guard (q.1.2,q.2))

def packets (q : Query) : List Mixed := guard q :: (scopes q).map (Factor.part q.1)

def Admits (q : Query) (bit : Bool) : Prop :=
  ∃ a, q.1.1.Holds a ∧ q.1.2.eval a = true ∧ a q.2 = bit

def groundPin (v : Nat) (bit : Bool) (p : Mixed) : Mixed := ContextGround.rewrite p [(v,bit)]

theorem ground_pin_sat (v : Nat) (bit : Bool) (p : Mixed) :
    Satisfiable (groundPin v bit p) ↔ Admits (p,v) bit :=
  exists_congr fun a => (ContextGround.rewrite_exact p [(v,bit)] a).trans (by simp only [List.forall_mem_singleton])

private theorem affine_guard {q : Query} {e : AffineEquation Nat} :
    e ∈ (guard q).1 ↔ e ∈ q.1.1 ∧ ∀ v ∈ e.vars,v = q.2 := by
  simp only [guard,List.mem_filter,List.all_eq_true,beq_iff_eq]

private theorem occurs_affine {q : Query} {e : AffineEquation Nat} (used : e ∈ q.1.1) :
    incidenceRow e ∈ (graph q).1 := List.mem_append_left _ (List.mem_map_of_mem used)

private theorem occurs_clause {q : Query} {r : Clause Nat} (used : r ∈ q.1.2) :
    r ∈ (graph q).1 := List.mem_append_right _ used

private theorem affine_local {q : Query} {s : Names} {e : AffineEquation Nat}
    (used : e ∈ (Factor.part q.1 s).1) :
    incidenceRow e ∈ localRows (graph q).1 s := by
  obtain ⟨prior,seen⟩ := List.mem_filter.mp used
  obtain ⟨v,hv,atScope⟩ := List.any_eq_true.mp seen
  exact mem_local.mpr ⟨occurs_affine prior,(v,true),List.mem_map_of_mem hv,List.contains_iff_mem.mp atScope⟩

private theorem clause_local {q : Query} {s : Names} {r : Clause Nat}
    (used : r ∈ (Factor.part q.1 s).2) : r ∈ localRows (graph q).1 s := by
  obtain ⟨hr,l,hl,hScope⟩ := mem_local.mp used
  exact mem_local.mpr ⟨occurs_clause hr,l,hl,hScope⟩

private theorem affine_owner {q : Query} {e : AffineEquation Nat} (used : e ∈ q.1.1)
    {v : Nat} (seen : v ∈ e.vars) (off : v ≠ q.2) :
    ∃ s ∈ scopes q, e ∈ (Factor.part q.1 s).1 := by
  have inGraph : v ∈ (graph q).1.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨incidenceRow e,occurs_affine used,true,List.mem_map_of_mem seen⟩)
  obtain ⟨s,hs,there⟩ := Articulation.regions_cover inGraph off
  exact ⟨s,hs,List.mem_filter.mpr ⟨used,List.any_eq_true.mpr ⟨v,seen,List.contains_iff_mem.mpr there⟩⟩⟩

private theorem clause_owner {q : Query} {r : Clause Nat} (used : r ∈ q.1.2)
    {l : Lit} (seen : l ∈ r) (off : l.1 ≠ q.2) :
    ∃ s ∈ scopes q, r ∈ (Factor.part q.1 s).2 := by
  have inGraph : l.1 ∈ (graph q).1.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,occurs_clause used,l.2,seen⟩)
  obtain ⟨s,hs,there⟩ := Articulation.regions_cover inGraph off
  exact ⟨s,hs,mem_local.mpr ⟨used,l,seen,there⟩⟩

theorem packets_exact (q : Query) (bit : Bool) :
    Admits q bit ↔ ∀ p ∈ packets q, Satisfiable (groundPin q.2 bit p) := by
  constructor
  · rintro ⟨a,board,frame,pin⟩ p used
    have sat := (CNF.eval_eq_true_iff _ _).mp frame
    apply (ground_pin_sat _ _ _).mpr
    rcases List.mem_cons.mp used with rfl | rest
    · exact ⟨a,fun e he => board e (affine_guard.mp he).1,
        (CNF.eval_eq_true_iff _ _).mpr fun r hr => sat r (Articulation.mem_guard.mp hr).1,pin⟩
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp rest
      exact ⟨a,fun e he => board e (List.mem_filter.mp he).1,
        (CNF.eval_eq_true_iff _ _).mpr fun r hr => sat r (mem_local.mp hr).1,pin⟩
  · intro each
    classical
    obtain ⟨g,gBoard,gFrame,gPin⟩ :=
      (ground_pin_sat _ _ _).mp (each (guard q) List.mem_cons_self)
    have localWorks (s : Names) (hs : s ∈ scopes q) : Admits (Factor.part q.1 s,q.2) bit :=
      (ground_pin_sat _ _ _).mp (each _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)))
    let model (s : Names) (hs : s ∈ scopes q) := (localWorks s hs).choose
    let located (v : Nat) := ∃ s ∈ scopes q,v ∈ s
    let joined (v : Nat) := if h : located v then model h.choose h.choose_spec.1 v else bit
    have atPin : joined q.2 = bit := by
      have outside : ¬ located q.2 := fun ⟨_,hs,used⟩ => Articulation.region_excludes hs used
      exact dite_eq_right outside
    have agrees (s : Names) (hs : s ∈ scopes q) (v : Nat) (where_ : v ∈ s ∨ v = q.2) :
        joined v = model s hs v := by
      rcases where_ with inside | rfl
      · have h : located v := ⟨s,hs,inside⟩
        have same := Articulation.regions_agree h.choose_spec.1 hs h.choose_spec.2 inside
        unfold joined
        rw [dite_eq_left h]
        simp only [same]
      · exact atPin.trans (localWorks s hs).choose_spec.2.2.symm
    refine ⟨joined,?_,(CNF.eval_eq_true_iff _ _).mpr ?_,atPin⟩
    · intro e he
      by_cases entire : ∀ v ∈ e.vars,v = q.2
      · have same : e.vars.map joined = e.vars.map g :=
          List.map_congr_left (fun v hv => by rw [entire _ hv,atPin,gPin])
        simpa only [AffineEquation.Holds,same] using gBoard e (affine_guard.mpr ⟨he,entire⟩)
      · push Not at entire
        obtain ⟨v,hv,off⟩ := entire
        obtain ⟨s,hs,placed⟩ := affine_owner he hv off
        have same : e.vars.map joined = e.vars.map (model s hs) := by
          apply List.map_congr_left
          intro x hx
          by_cases atCut : x = q.2
          · exact agrees s hs x (.inr atCut)
          · exact agrees s hs x (.inl (Articulation.region_closed hs (affine_local placed)
              (List.mem_map_of_mem (f := fun w => (w,true)) hx) atCut))
        simpa only [AffineEquation.Holds,same] using (localWorks s hs).choose_spec.1 e placed
    · intro r hr
      by_cases entire : ∀ l ∈ r,l.1 = q.2
      · have found := (CNF.eval_eq_true_iff _ _).mp gFrame r (Articulation.mem_guard.mpr ⟨hr,entire⟩)
        obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff _ _).mp found
        exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,hl,by simpa only [entire l hl,atPin,gPin] using good⟩
      · push Not at entire
        obtain ⟨l,hl,off⟩ := entire
        obtain ⟨s,hs,placed⟩ := clause_owner hr hl off
        have found := (CNF.eval_eq_true_iff _ _).mp (localWorks s hs).choose_spec.2.1 r placed
        obtain ⟨w,hw,good⟩ := (Clause.eval_eq_true_iff _ _).mp found
        have same : joined w.1 = model s hs w.1 := by
          by_cases atCut : w.1 = q.2
          · exact agrees s hs _ (.inr atCut)
          · exact agrees s hs _ (.inl (Articulation.region_closed hs (clause_local placed) hw atCut))
        exact (Clause.eval_eq_true_iff _ _).mpr ⟨w,hw,same.trans good⟩

def refinePart (v : Nat) (bit : Bool) (p : Mixed) : List Mixed :=
  Factor.pieces (Factor.ground (groundPin v bit p))

def sidePieces (v : Nat) (ps : List Mixed) (bit : Bool) : List Mixed :=
  ps.flatMap (refinePart v bit)

theorem side_pieces_exact (q : Query) (bit : Bool) :
    Admits q bit ↔ ∀ p ∈ sidePieces q.2 (packets q) bit,Satisfiable p := by
  rw [packets_exact]
  have equivalent (p : Mixed) :
      Satisfiable (Factor.ground (groundPin q.2 bit p)) ↔ Satisfiable (groundPin q.2 bit p) :=
    exists_congr (Factor.ground_exact _)
  simp only [sidePieces,List.forall_mem_flatMap,refinePart,←Factor.pieces_sat,equivalent]

def side (rank cap held width : Nat) (v : Nat) (ps : List Mixed) (bit : Bool) : Option Bool :=
  Factor.collect rank cap held width (sidePieces v ps bit)

theorem side_exact {q : Query} {bit answer : Bool} {rank cap held width : Nat}
    (hit : side rank cap held width q.2 (packets q) bit = some answer) :
    answer = true ↔ Admits q bit := by
  rw [side_pieces_exact]
  cases answer
  · obtain ⟨p,hp,rejected⟩ := (Factor.collect_false ..).mp hit
    exact iff_of_false (by decide) fun each =>
      Bool.false_ne_true ((Factor.ask_exact rejected).mpr (each p hp))
  · exact iff_of_true rfl fun p hp => (Factor.ask_exact ((Factor.collect_true ..).mp hit p hp)).mp rfl

def CommonPivot (s : Mixed) (v : Nat) : Prop :=
  ∀ e ∈ s.1, e.vars.length ≤ 2 ∨ (e.vars.length ≤ 3 ∧ v ∈ e.vars)

private theorem rewrite_pivot {s : Mixed} {v : Nat} (h : CommonPivot s v) (ps : Clause Nat) :
    CommonPivot (ContextGround.rewrite s ps) v := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  let next := ContextGround.reduceRow ps r
  have trimmed : next.vars.Sublist r.vars := List.filter_sublist
  by_cases narrow : next.vars.length ≤ 2
  · exact .inl narrow
  · rcases h r hr with old | ⟨wide,pivot⟩
    · exact (narrow (trimmed.length_le.trans old)).elim
    · have exactSize : next.vars.length = r.vars.length := by
        have atMost := trimmed.length_le
        omega
      exact .inr ⟨trimmed.length_le.trans wide,(trimmed.eq_of_length exactSize).symm ▸ pivot⟩

private theorem local_answer {s : Mixed} {v rank cap held width : Nat}
    (thin : ProjectedPins.Binary s.2) (fit : CommonPivot s v) :
    ∃ b, Factor.ask rank cap held width s = some b := by
  by_cases present : v ∈ XORSAT.labels s.1
  · exact Factor.ask_decides_of_pivot thin present fit
  · have narrow : AffineWidthTwo.Narrow s.1 := by
      intro e he
      exact (fit e he).elim id fun ⟨_,hv⟩ => (present (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)).elim
    obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp ((Split.narrow_recognizes s).mpr ⟨narrow,thin⟩)
    exact ⟨b,by simp only [Factor.ask,found,Option.orElse_some]⟩

theorem side_decides {rank cap held width : Nat} {q : Query} (bit : Bool)
    (cover : ∀ p ∈ packets q, ProjectedPins.Binary p.2 ∧ ∃ v, CommonPivot p v) :
    ∃ b, side rank cap held width q.2 (packets q) bit = some b := by
  have ready : ∀ p ∈ sidePieces q.2 (packets q) bit, ∃ b, Factor.ask rank cap held width p = some b := by
    intro piece used
    obtain ⟨parent,listed,found⟩ := List.mem_flatMap.mp used
    obtain ⟨thin,w,fit⟩ := cover parent listed
    let t := groundPin q.2 bit parent
    let p := Factor.ground t
    have pinnedBinary : ProjectedPins.Binary t.2 := ContextGround.rewrite_binary thin [(q.2,bit)]
    have pinnedPivot : CommonPivot t w := rewrite_pivot fit [(q.2,bit)]
    have binary : ProjectedPins.Binary p.2 := by
      change ProjectedPins.Binary (Factor.ground t).2
      rw [Factor.ground]
      exact ContextGround.rewrite_binary pinnedBinary (Factor.learned t)
    have parentFits : CommonPivot p w := by
      change CommonPivot (Factor.ground t) w
      rw [Factor.ground]
      exact rewrite_pivot pinnedPivot (Factor.learned t)
    rcases List.mem_cons.mp found with constant | rest
    · rw [constant]
      refine local_answer (v := w) (fun r seen => binary r (List.mem_filter.mp seen).1) ?_
      exact fun e he => parentFits e (List.mem_filter.mp he).1
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp rest
      refine local_answer (v := w) (fun r seen => binary r (mem_local.mp seen).1) ?_
      exact fun e he => parentFits e (List.mem_filter.mp he).1
  by_cases bad : ∃ p ∈ sidePieces q.2 (packets q) bit, Factor.ask rank cap held width p = some false
  · exact ⟨false,(Factor.collect_false ..).mpr bad⟩
  · refine ⟨true,(Factor.collect_true ..).mpr fun p hp => ?_⟩
    obtain ⟨value,result⟩ := ready p hp
    cases value
    · exact (bad ⟨p,hp,result⟩).elim
    · exact result

def finish (rank cap held width : Nat) (v : Nat) (ps : List Mixed) : Option Bool :=
  let low := side rank cap held width v ps false
  if low == some true then some true else Split.combine (low,side rank cap held width v ps true)

def tryAt (rank cap held width : Nat) (q : Query) : Option Bool :=
  finish rank cap held width q.2 (packets q)

theorem try_at_pair (rank cap held width : Nat) (q : Query) :
    tryAt rank cap held width q =
      Split.combine (side rank cap held width q.2 (packets q) false,side rank cap held width q.2 (packets q) true) := by
  unfold tryAt finish
  cases side rank cap held width q.2 (packets q) false with
  | none => rfl
  | some b => cases b <;> simp [Split.combine]

private theorem split_complete (q : Query) : Admits q false ∨ Admits q true ↔ Satisfiable q.1 := by
  constructor
  · rintro (⟨a,board,clauses,_⟩ | ⟨a,board,clauses,_⟩) <;> exact ⟨a,board,clauses⟩
  · rintro ⟨a,board,clauses⟩
    cases value : a q.2
    · exact .inl ⟨a,board,clauses,value⟩
    · exact .inr ⟨a,board,clauses,value⟩

theorem try_at_exact {q : Query} {b : Bool} {rank cap held width : Nat}
    (hit : tryAt rank cap held width q = some b) : b = true ↔ Satisfiable q.1 := by
  rw [try_at_pair] at hit
  generalize hl : side rank cap held width q.2 (packets q) false = l at hit
  generalize hr : side rank cap held width q.2 (packets q) true = r at hit
  have low : ∀ a, l = some a → (a = true ↔ Admits q false) :=
    fun _ h => side_exact (hl.trans h)
  have high : ∀ a, r = some a → (a = true ↔ Admits q true) :=
    fun _ h => side_exact (hr.trans h)
  rw [←split_complete]
  rcases l with _ | (_ | _) <;> rcases r with _ | (_ | _) <;>
    simp [Split.combine] at low high hit ⊢ <;> subst b <;> simp_all

def scan (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (Split.candidates s).findSome? fun v => tryAt rank cap held width (s,v)

theorem scan_exact {s : Mixed} {b : Bool} {rank cap held width : Nat}
    (hit : scan rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨_,_,trial⟩ := List.exists_of_findSome?_eq_some hit
  exact try_at_exact trial

theorem scan_from_trial {s : Mixed} {v : Nat} {b : Bool} {rank cap held width : Nat}
    (inPool : v ∈ Split.candidates s) (trial : tryAt rank cap held width (s,v) = some b) :
    scan rank cap held width s = some b := by
  cases h : scan rank cap held width s with
  | none => cases trial.symm.trans (List.findSome?_eq_none_iff.mp h v inPool)
  | some x => exact congrArg some (Bool.eq_iff_iff.mpr ((scan_exact h).trans (try_at_exact trial).symm))

def attemptMixed (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  let g := Factor.ground s
  (Factor.collect rank cap held width (Factor.pieces g)).orElse fun _ => scan rank cap held width g

theorem attempt_mixed_exact {s : Mixed} {rank cap held width : Nat} {b : Bool}
    (hit : attemptMixed rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases h : Factor.attemptMixed rank cap held width s with
  | none =>
    change Factor.collect rank cap held width (Factor.pieces (Factor.ground s)) = none at h
    exact (scan_exact (by simpa only [attemptMixed,h,Option.orElse_none] using hit)).trans
      (exists_congr (Factor.ground_exact s))
  | some a =>
    have early := h
    change Factor.collect rank cap held width (Factor.pieces (Factor.ground s)) = some a at early
    have same : a = b := by simpa only [attemptMixed,early,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ Factor.attempt_mixed_exact h

def attempt (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  attemptMixed rank cap held width (Raw.decode f)

theorem attempt_exact {f : CNF Nat} {rank cap held width : Nat} {b : Bool}
    (hit : attempt rank cap held width f = some b) : b = true ↔ f.Satisfiable :=
  (attempt_mixed_exact hit).trans (Raw.decode_sat _)

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rank cap held width f).orElse fun _ => Split.solveCNF rank cap held width f

theorem solve_cnf_exact {f : CNF Nat} {rank cap held width : Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases h : attempt rank cap held width f with
  | none => exact Split.solve_cnf_exact (by simpa only [solveCNF,h,Option.orElse_none] using hit)
  | some x =>
    have same : x = b := by simpa only [solveCNF,h,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ attempt_exact h

theorem solve_cnf_retains {f : CNF Nat} {rank cap held width : Nat} {b : Bool}
    (old : Factor.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  cases h : attempt rank cap held width f with
  | some a =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (Factor.solve_cnf_exact old).symm)
    simp only [solveCNF,h,Option.orElse_some,same]
  | none =>
    have earlier : Factor.attempt rank cap held width f = none := by
      cases t : Factor.attempt rank cap held width f with
      | none => rfl
      | some a =>
        change Factor.collect rank cap held width (Factor.pieces (Factor.ground (Raw.decode f))) = some a at t
        simp only [attempt,attemptMixed,t,Option.orElse_some] at h
        exact h
    have prior : Split.solveCNF rank cap held width f = some b :=
      by simpa only [Factor.solveCNF,earlier,Option.orElse_none] using old
    simp only [solveCNF,h,Option.orElse_none,prior]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator
