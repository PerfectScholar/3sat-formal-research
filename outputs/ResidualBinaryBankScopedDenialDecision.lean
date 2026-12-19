import ResidualBinaryBankScopedDenialCoverage

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows localProjection)
open BoundaryStates (MajorityClosed)

set_option maxHeartbeats 1150000
set_option maxRecDepth 12500

def banks (entries : List Entry) (p : Input) : Banks :=
  TernaryTriples.withFrame (frame entries p.2) p

abbrev ownBanks (p : Input) := banks (cache p.1) p

theorem ownBanks_size (p : Input) : (ownBanks p).length ≤ 4 := by
  simp [ownBanks,banks,TernaryTriples.withFrame,JointPivot.pool]

theorem ownBanks_width {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3) :
    ∀ g ∈ ownBanks p,∀ r ∈ g,r.length ≤ 2 := by
  intro g used r row
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
  exact (List.mem_append.mp row).elim (frame_width p r) (localBank_width wide hb r)

theorem ownBanks_refines {p : Input} (shape : p.1.IsExactThreeDistinct) (a : Nat → Bool) :
    Models (ownBanks p) a ↔ Models (TernaryTriples.ownBanks p) a ∧ (frame (cache p.1) p.2).eval a = true := by
  rw [ownBanks,banks,TernaryTriples.withFrame_model,TernaryTriples.ownBanks,TernaryTriples.banks,
    TernaryTriples.withFrame_model]
  exact ⟨fun ⟨new,localModel⟩ => ⟨⟨frame_subsumes shape new,localModel⟩,new⟩,
    fun ⟨⟨_,localModel⟩,new⟩ => ⟨new,localModel⟩⟩

theorem recognition_extends {p : Input} (shape : p.1.IsExactThreeDistinct)
    (old : exactCheck (TernaryTriples.ownBanks p) = true) : exactCheck (ownBanks p) = true := by
  have wide : ∀ r ∈ p.1,r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have closed := (exactCheck_iff_majority (TernaryTriples.ownBanks_size p) (TernaryTriples.ownBanks_width shape)).mp old
  apply (exactCheck_iff_majority (ownBanks_size p) (ownBanks_width wide)).mpr
  intro a b c ha hb hc
  obtain ⟨oldA,fa⟩ := (ownBanks_refines shape a).mp ha
  obtain ⟨oldB,fb⟩ := (ownBanks_refines shape b).mp hb
  obtain ⟨oldC,fc⟩ := (ownBanks_refines shape c).mp hc
  exact (ownBanks_refines shape _).mpr ⟨closed a b c oldA oldB oldC,
    BinaryCoreSummary.widthTwo_majority _ (frame_width p) a b c fa fb fc⟩

def projectWith (entries : List Entry) (p : Input) : Option (CNF Nat) :=
  (summary (banks entries p)).map (finish p)

def decideWith (entries : List Entry) (p : Input) : Option Bool :=
  (projectWith entries p).bind TwoTerminal.finishBinary

theorem projection_exact {p : Input} {out : CNF Nat}
    (wide : ∀ r ∈ p.1,r.length ≤ 3) (hit : projectWith (cache p.1) p = some out) (a : Nat → Bool) :
    out.eval a = true ↔ (PairProjection.project p).eval a = true := by
  obtain ⟨g,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size p) (ownBanks_width wide) chosen
  rw [finish_exact thin a,meaning a,ownBanks,banks,TernaryTriples.withFrame_model,PairProjection.project,
    CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨⟨_,localModel⟩,outer⟩ => ⟨outer,localModel⟩,
    fun ⟨outer,localModel⟩ => ⟨⟨frame_sound outer,localModel⟩,outer⟩⟩

theorem project_sat {p : Input} {out : CNF Nat} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (hit : projectWith (cache p.1) p = some out) : out.Satisfiable ↔ p.1.Satisfiable :=
  (exists_congr (projection_exact wide hit)).trans (PairProjection.project_sat p)

theorem decideWith_sound {p : Input} {b : Bool} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (hit : decideWith (cache p.1) p = some b) : b = true ↔ p.1.Satisfiable := by
  obtain ⟨out,projected,chosen⟩ := Option.bind_eq_some_iff.mp hit
  exact (TwoTerminal.finishBinary_sound chosen).trans (project_sat wide projected)

private theorem retained_subset (p : Input) {new old : CNF Nat}
    (thinNew : ∀ r ∈ new,r.length ≤ 2) (thinOld : ∀ r ∈ old,r.length ≤ 2)
    (implies : ∀ a,new.eval a = true → old.eval a = true) :
    kept p new ⊆ kept p old := by
  intro r used
  obtain ⟨base,missing⟩ := List.mem_filter.mp used
  refine List.mem_filter.mpr ⟨base,?_⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro yes
  have old_entails := (JointPivot.implies_spec old [r] thinOld).mp yes
  have new_entails := (JointPivot.implies_spec new [r] thinNew).mpr
    (fun a hold => old_entails a (implies a hold))
  change (!JointPivot.implies (new,[r])) = true at missing
  simp [new_entails] at missing

theorem decideWith_retains {p : Input} {b : Bool} (shape : p.1.IsExactThreeDistinct)
    (old : TernaryTriples.decideWith (TernaryPairs.catalogue p.1) (TernaryTriples.cache p.1) p = some b) :
    decideWith (cache p.1) p = some b := by
  obtain ⟨prior,priorHit,priorAnswer⟩ := Option.bind_eq_some_iff.mp old
  obtain ⟨g,gChosen,rfl⟩ := Option.map_eq_some_iff.mp priorHit
  have checkOld : exactCheck (TernaryTriples.ownBanks p) = true := by
    change summary (TernaryTriples.ownBanks p) = some g at gChosen
    unfold summary at gChosen
    split at gChosen
    · assumption
    · contradiction
  have checkNew := recognition_extends shape checkOld
  let h := compact (hull (ownBanks p))
  have hChosen : summary (ownBanks p) = some h := by simp [summary,checkNew,h]
  have wide : ∀ r ∈ p.1,r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have ⟨thinOld,oldModel,_⟩ :=
    summary_exact (TernaryTriples.ownBanks_size p) (TernaryTriples.ownBanks_width shape) gChosen
  have ⟨thinNew,newModel,_⟩ := summary_exact (ownBanks_size p) (ownBanks_width wide) hChosen
  have retained := retained_subset p thinNew thinOld (fun a good =>
    (oldModel a).mpr ((ownBanks_refines shape a).mp ((newModel a).mp good)).1)
  have finalOld := (TernaryPairs.finishBinary_available (finish p g)).mp (by rw [priorAnswer]; rfl)
  have finalNew : ∀ r ∈ finish p h,r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp (List.mem_dedup.mp hr) with first | rest
    · exact thinNew r first
    · exact finalOld r (List.mem_dedup.mpr (List.mem_append_right _ (retained rest)))
  have avail := (TernaryPairs.finishBinary_available (finish p h)).mpr finalNew
  have projected : projectWith (cache p.1) p = some (finish p h) := by
    unfold projectWith
    rw [hChosen,Option.map_some]
  cases result : TwoTerminal.finishBinary (finish p h) with
  | none => simp [result] at avail
  | some d =>
    have accepted : decideWith (cache p.1) p = some d := by rw [decideWith,projected,Option.bind_some,result]
    have eq := Bool.eq_iff_iff.mpr
      ((decideWith_sound wide accepted).trans (TernaryTriples.decideWith_sound shape old).symm)
    exact accepted.trans (congrArg some eq)

def scan (f : CNF Nat) (entries : List Entry) : Option Bool :=
  (PairUniversalErase.pairs f).findSome? fun ends => decideWith entries (f,ends)

theorem scan_sound {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) {b : Bool}
    (hit : scan f (cache f) = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,answer,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact decideWith_sound wide answer

theorem scan_covers {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) {ends : Nat × Nat} {b : Bool}
    (used : ends ∈ PairUniversalErase.pairs f) (hit : decideWith (cache f) (f,ends) = some b) :
    scan f (cache f) = some b := by
  cases answer : scan f (cache f) with
  | none =>
    unfold scan at answer
    have fails := List.findSome?_eq_none_iff.mp answer ends used
    rw [hit] at fails
    contradiction
  | some c =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((scan_sound wide answer).trans (decideWith_sound wide hit).symm))

def probe (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then scan f (cache f) else none

def solve (f : CNF Nat) : Option Bool :=
  (probe f).orElse fun _ => TernaryTriples.solve f

theorem probe_sound {f : CNF Nat} {b : Bool} (hit : probe f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold probe at hit
  split at hit
  · next yes => exact scan_sound (fun r hr => ((EUThreeSAT.syntaxCheck_iff _).mp yes r hr).1.le) hit
  · contradiction

theorem solve_sound {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases prior : probe f with
  | none => exact TernaryTriples.solve_sound (by simpa [solve,prior] using hit)
  | some _ => exact probe_sound (by simpa [solve,prior] using hit)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : TernaryTriples.solve f = some b) :
    solve f = some b := by
  cases prior : probe f with
  | none => simpa [solve,prior] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr ((probe_sound prior).trans (TernaryTriples.solve_sound old).symm)
    simp [solve,prior,same]

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial
