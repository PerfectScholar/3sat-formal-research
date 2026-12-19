import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredDensePadding
import ResidualUniformAutarkyNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000

def NegativeCover (f : CNF Nat) : Prop :=
  ∀ v ∈ f.distinctVars,∃ r ∈ f,(v,false) ∈ r ∧ ∀ l ∈ r,l.2 = false

private theorem aux_autarky (f : CNF Nat) :
    AutarkyWidth.Autarky (Padding.pad f) (Finset.range 6 ∩ (Padding.pad f).vars.toFinset) (fun _ => true) := by
  intro r hr touched
  rcases List.mem_append.mp hr with core | extra
  · obtain ⟨l,hl,marked⟩ := touched
    obtain ⟨v,_,atName⟩ := Padding.source_lit core hl
    have small := Finset.mem_range.mp (Finset.mem_inter.mp marked).1
    unfold Padding.home at atName
    omega
  · obtain ⟨l,hl,small,sign⟩ := Padding.attachment_paid extra
    have live := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
    exact ⟨l,hl,Finset.mem_inter.mpr ⟨Finset.mem_range.mpr small,List.mem_toFinset.mpr live⟩,sign.symm⟩

theorem no_source_candidate {f : CNF Nat} (cover : NegativeCover f) {v : Nat} (hv : v ∈ f.distinctVars) :
    Padding.home v ∉ (UniformAutarky.greatest (Padding.pad f) true).toFinset := by
  intro marked
  obtain ⟨r,hr,inside,negative⟩ := cover v hv
  have core : r.relabel Padding.home ∈ Padding.pad f :=
    List.mem_append_left _ (List.mem_map_of_mem hr)
  have touches : ∃ l ∈ r.relabel Padding.home,
      l.1 ∈ (UniformAutarky.greatest (Padding.pad f) true).toFinset :=
    ⟨(Padding.home v,false),List.mem_map_of_mem inside,marked⟩
  obtain ⟨l,hl,_,sign⟩ := UniformAutarky.greatest_sound (Padding.pad f) true _ core touches
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  change true = j.2 at sign
  rw [negative j hj] at sign
  contradiction

private theorem erase_attachments (f : CNF Nat) :
    UniformAutarky.erase (UniformAutarky.greatest (Padding.pad f) true) (Padding.attachments f) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr ok
  obtain ⟨l,hl,small,_⟩ := Padding.attachment_paid hr
  have live : l.1 ∈ (Padding.pad f).vars := CNF.mem_distinctVars.mp
    (active (List.mem_append_right _ hr) hl)
  let chosen := UniformAutarky.greatest (Padding.pad f) true
  have marked : l.1 ∈ chosen.toFinset := UniformAutarky.greatest_contains (aux_autarky f)
    (fun _ h => (Finset.mem_inter.mp h).2)
    (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr small,List.mem_toFinset.mpr live⟩)
  exact ((UniformAutarky.mem_erase (allowed := chosen)).mp (List.mem_filter.mpr ⟨hr,ok⟩)).2 l hl marked

private theorem step_only_source (f : CNF Nat) :
    UniformAutarky.step (Padding.pad f) true =
      UniformAutarky.erase (UniformAutarky.greatest (Padding.pad f) true) (f.relabel Padding.home) := by
  let chosen := UniformAutarky.greatest (Padding.pad f) true
  change (f.relabel Padding.home ++ Padding.attachments f).filter _ = _
  rw [List.filter_append]
  change UniformAutarky.erase chosen (f.relabel Padding.home) ++
    UniformAutarky.erase chosen (Padding.attachments f) = _
  rw [erase_attachments,List.append_nil]

theorem step_source_sublist (f : CNF Nat) :
    (UniformAutarky.step (Padding.pad f) true).Sublist (f.relabel Padding.home) := by
  rw [step_only_source]
  exact UniformAutarky.erase_sublist _ _

theorem step_recovers {f : CNF Nat} (cover : NegativeCover f) :
    UniformAutarky.step (Padding.pad f) true = f.relabel Padding.home := by
  let chosen := UniformAutarky.greatest (Padding.pad f) true
  have kept : (UniformAutarky.erase chosen (f.relabel Padding.home)) = f.relabel Padding.home := by
    apply List.filter_eq_self.mpr
    intro r hr
    have unaffected (l : Lit) (hl : l ∈ r) : l.1 ∉ chosen.toFinset := by
      obtain ⟨v,hv,same⟩ := Padding.source_lit hr hl
      rw [same]
      exact no_source_candidate cover hv
    exact (List.mem_filter.mp ((UniformAutarky.mem_erase (allowed := chosen)).mpr ⟨hr,unaffected⟩)).2
  exact (step_only_source f).trans kept

def tryRegion (f : CNF Nat) : Option Bool := TwoTerminal.finishBinary (Regions.run f)

theorem tryRegion_sound {f : CNF Nat} {b : Bool} (h : tryRegion f = some b) : b = true ↔ f.Satisfiable :=
  (TwoTerminal.finishBinary_sound h).trans (Regions.run_sat f)

def afterLocal (original reduced : CNF Nat) : Option Bool :=
  (tryRegion reduced).orElse fun _ => if original == reduced then none else tryRegion original

def staged (original reduced : CNF Nat) : Option Bool :=
  (evalPhase reduced).orElse fun _ => afterLocal original reduced

def attemptCNF (f : CNF Nat) : Option Bool := staged f (UniformAutarky.step f true)

theorem staged_sound {f g : CNF Nat} (same : g.Satisfiable ↔ f.Satisfiable)
    {b : Bool} (h : staged f g = some b) : b = true ↔ f.Satisfiable := by
  cases factored : evalPhase g with
  | some x =>
    have eq : x = b := by simpa [staged,factored] using h
    exact eq ▸ (eval_sound factored).trans same
  | none =>
    cases localResult : tryRegion g with
    | some x =>
      have eq : x = b := by simpa [staged,factored,afterLocal,localResult] using h
      exact eq ▸ (tryRegion_sound localResult).trans same
    | none =>
      by_cases equal : f == g
      · simp [staged,factored,afterLocal,localResult,equal] at h
      · exact tryRegion_sound (by simpa [staged,factored,afterLocal,localResult,equal] using h)

theorem attemptCNF_sound {f : CNF Nat} {b : Bool} (h : attemptCNF f = some b) :
    b = true ↔ f.Satisfiable := staged_sound (UniformAutarky.step_sat f true) h

theorem attemptCNF_retains {f : CNF Nat} {b : Bool} (h : tryRegion f = some b) :
    attemptCNF f = some b := by
  let g := UniformAutarky.step f true
  have same := UniformAutarky.step_sat f true
  change staged f g = some b
  cases factored : evalPhase g with
  | some x =>
    have eq := Bool.eq_iff_iff.mpr (((eval_sound factored).trans same).trans (tryRegion_sound h).symm)
    simp [staged,factored,eq]
  | none =>
    cases localResult : tryRegion g with
    | some x =>
      have eq := Bool.eq_iff_iff.mpr (((tryRegion_sound localResult).trans same).trans (tryRegion_sound h).symm)
      simp [staged,factored,afterLocal,localResult,eq]
    | none =>
      by_cases equal : f == g
      · rw [← beq_iff_eq.mp equal] at localResult
        rw [h] at localResult
        contradiction
      · simp [staged,factored,afterLocal,localResult,equal,h]

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev D := encPair C C

attribute [local irreducible] Regions.run TwoTerminal.finishBinary in
theorem tryRegion_poly : ComputableInPolyTime tryRegion C O :=
  (TwoTerminal.finishBinary_poly.comp Regions.run_poly).of_enc_eq (fun _ => by unfold tryRegion; rfl)

attribute [local irreducible] tryRegion in
theorem afterLocal_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => afterLocal p.1 p.2) D O := by
  have check := beq (fst C C) (snd C C)
  have fallback := check.ite (const none) (tryRegion_poly.comp (fst C C))
  have first := tryRegion_poly.comp (snd C C)
  have yes := (optionSome B).comp (snd D B)
  exact (optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b) first fallback yes).of_enc_eq
    (fun p => by cases h : tryRegion p.2 <;> simp [afterLocal,h])

attribute [local irreducible] evalPhase afterLocal in
theorem staged_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => staged p.1 p.2) D O := by
  have first := evalPhase_poly.comp (snd C C)
  have yes := (optionSome B).comp (snd D B)
  exact (optionElimWithInput (body := fun (_ : CNF Nat × CNF Nat) b => some b) first afterLocal_poly yes).of_enc_eq
    (fun p => by cases h : evalPhase p.2 <;> simp [staged,h])

attribute [local irreducible] staged UniformAutarky.step in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O :=
  (staged_poly.comp (id'.prod (UniformAutarky.step_poly true))).of_enc_eq
    (fun _ => by unfold attemptCNF; rfl)

def attempt (q : Query) : Option Bool := attemptCNF (SignedQuotient.reduce (UnitGround.prepare q))

theorem attempt_sound {q : Query} {b : Bool} (h : attempt q = some b) : b = true ↔ Pinned q :=
  (attemptCNF_sound h).trans
    ((SignedQuotient.reduce_sat (UnitGround.prepare_width q)).trans (UnitGround.prepare_exact q))

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  (attempt q).elim (Reuse.solve limit cap q) some

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (h : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases found : attempt q with
  | none => exact Reuse.solve_sound (by simpa only [solve,found,Option.elim_none] using h)
  | some x =>
    have eq := Option.some.inj (show some x = some b by simpa only [solve,found,Option.elim_some] using h)
    exact eq ▸ attempt_sound found

attribute [local irreducible] attempt attemptCNF Regions.attempt Regions.solve Reuse.solve in
theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool} (h : Regions.solve limit cap q = some b) :
    solve limit cap q = some b := by
  cases new : attempt q with
  | some x =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_sound new).trans (Regions.solve_sound h).symm)
    simp only [solve,new,Option.elim_some,eq]
  | none =>
    cases old : Regions.attempt q with
    | some x =>
      have oldStage : tryRegion (SignedQuotient.reduce (UnitGround.prepare q)) = some x := by
        unfold tryRegion
        unfold Regions.attempt at old
        exact old
      have would := attemptCNF_retains oldStage
      unfold attempt at new
      rw [new] at would
      have impossible : (none : Option Bool) ≠ some x := by simp
      exact (impossible would).elim
    | none =>
      unfold Regions.solve at h
      rw [old] at h
      simpa only [solve,new,Option.elim_none] using h

attribute [local irreducible] attemptCNF SignedQuotient.reduce UnitGround.prepare in
theorem attempt_poly : ComputableInPolyTime attempt encQuery O := by
  have reduced : ComputableInPolyTime (fun q : Query => SignedQuotient.reduce (UnitGround.prepare q)) encQuery C :=
    SignedQuotient.reduce_poly.comp UnitGround.prepare_poly
  exact (attemptCNF_poly.comp reduced).of_enc_eq (fun _ => by unfold attempt; rfl)

attribute [local irreducible] attempt Reuse.solve in
theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) encQuery O :=
  (optionElimWithInput (body := fun (_ : Query) b => some b) attempt_poly (Reuse.solve_poly limit cap)
    ((optionSome B).comp (snd encQuery B))).of_enc_eq (fun q => by cases h : attempt q <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry

