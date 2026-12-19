import ResidualImplicationSyndromeLeafHistoryNative

/-! Project independent components locally, then conjoin their unit reports. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Components

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open Partition (pack layout)
open History (Accepts)

set_option maxHeartbeats 2200000
set_option maxRecDepth 13500

theorem layout_permits (q : Query) (live : Names) (a : Nat → Bool) :
    permits q live a ↔ ∀ p ∈ layout q, permits p (boundary p live) a := by
  constructor
  · rintro ⟨b,model,same⟩ p hp
    exact ⟨b,(Partition.layout_exact q b).mpr model p hp,
      fun v hv => same v (boundary_mem.mp hv).2⟩
  · intro choices
    obtain ⟨b,model,same⟩ := Partition.glue_agrees (layout q) (Partition.layout_separated q) live a
      (fun p hp => by
        obtain ⟨b,model,same⟩ := choices p hp
        exact ⟨b,model,fun v hv hl => same v (boundary_mem.mpr ⟨hv,hl⟩)⟩)
    exact ⟨b,(Partition.layout_exact q b).mp model,same⟩

def rejects : Status → Bool
  | none => false
  | some m => !m.1

def units (s : Status) : Clause Nat := (s.map Prod.snd).getD []

def combine (xs : List Status) : Status :=
  if xs.any rejects then some (false,[])
  else if xs.contains none then none
  else some (true,xs.flatMap units)

theorem combine_exact {α : Type} {ps : List α} {report : α → Status}
    {P : α → Prop} (a : Nat → Bool)
    (sound : ∀ p ∈ ps, ∀ m, report p = some m → (Accepts m a ↔ P p))
    {out : Message} (hit : combine (ps.map report) = some out) :
    Accepts out a ↔ ∀ p ∈ ps, P p := by
  let xs := ps.map report
  change combine xs = some out at hit
  by_cases bad : xs.any rejects = true
  · have same : (false,([] : Clause Nat)) = out := by simpa [combine,bad] using hit
    subst out
    have noModel : ¬ (∀ p ∈ ps, P p) := by
      intro all
      obtain ⟨r,hr,failed⟩ := List.any_eq_true.mp bad
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      cases tested : report p with
      | none => simp [tested,rejects] at failed
      | some m =>
        have yes := ((sound p hp m tested).mpr (all p hp)).1
        simp [tested,rejects,yes] at failed
    simp [Accepts,noModel]
  · by_cases pending : none ∈ xs
    · simp [combine,bad,pending] at hit
    · have same : (true,xs.flatMap units) = out := by simpa [combine,bad,pending] using hit
      subst out
      have live (p : α) (hp : p ∈ ps) : ∃ m, report p = some m ∧ m.1 = true := by
        have listed : report p ∈ xs := List.mem_map_of_mem hp
        cases tested : report p with
        | none => exact (pending (tested ▸ listed)).elim
        | some m =>
          refine ⟨m,rfl,?_⟩
          apply Bool.eq_true_of_not_eq_false
          intro no
          exact bad (List.any_eq_true.mpr ⟨report p,listed,by simp [tested,rejects,no]⟩)
      constructor
      · rintro ⟨_,fits⟩ p hp
        obtain ⟨m,tested,yes⟩ := live p hp
        apply (sound p hp m tested).mp
        refine ⟨yes,?_⟩
        intro r hr
        exact fits r (List.mem_flatMap.mpr ⟨report p,List.mem_map_of_mem hp,by simpa [units,tested] using hr⟩)
      · intro all
        refine ⟨rfl,?_⟩
        intro r hr
        obtain ⟨job,listed,seen⟩ := List.mem_flatMap.mp hr
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
        obtain ⟨m,tested,_⟩ := live p hp
        exact ((sound p hp m tested).mpr (all p hp)).2 r (by simpa [units,tested] using seen)

def reportPart (k : Nat) (live old : Names) (p : Query) : Status :=
  recover k p (boundary p live) (boundary p old)

def gather (k : Nat) (q : Query) (live old : Names) : List Status :=
  (layout q).map (reportPart k live old)

def factor (k : Nat) (q : Query) (live old : Names) : Status :=
  combine (gather k q live old)

theorem factor_exact {k : Nat} {q : Query} {live old : Names} {msg : Message}
    (hit : factor k q live old = some msg) (a : Nat → Bool) :
    Accepts msg a ↔ permits q live a := by
  have step := combine_exact (ps := layout q) (report := reportPart k live old)
    (P := fun p => permits p (boundary p live) a) a
    (fun _ _ _ out => recover_exact out a) hit
  exact step.trans (layout_permits q live a).symm

theorem factor_of_reports {k : Nat} {q : Query} {live old : Names}
    (ready : ∀ p ∈ layout q, (reportPart k live old p).isSome = true) :
    (factor k q live old).isSome = true := by
  have noneAbsent : none ∉ gather k q live old := by
    intro pending
    obtain ⟨p,hp,missing⟩ := List.mem_map.mp pending
    have exists_ := ready p hp
    rw [missing] at exists_
    contradiction
  by_cases bad : (gather k q live old).any rejects = true <;>
    simp [factor,combine,bad,noneAbsent]

def candidates (live old : Names) (p : Query) : Names :=
  retired (boundary p old) (boundary p live)

/-- Each old label can be tried in at most one component, even if it occurs many times. -/
theorem candidate_budget (q : Query) (live old : Names) :
    ((layout q).map (fun p => (candidates live old p).length)).sum ≤ old.dedup.length := by
  have belongs {p : Query} {v : Nat} (hv : v ∈ candidates live old p) :
      v ∈ names p ∧ v ∈ old :=
    boundary_mem.mp (retired_mem.mp hv).1
  have unique : ((layout q).flatMap (candidates live old)).Nodup := by
    rw [List.Nodup,List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro p _
      exact ((List.nodup_dedup (names p)).filter _).filter _
    · apply (Partition.layout_separated q).imp
      intro p r apart x hx y hy eq
      subst y
      exact List.disjoint_left.mp apart (belongs hx).1 (belongs hy).1
  rw [← List.length_flatMap]
  exact unique.length_le_of_subset fun v hv => by
    obtain ⟨p,_,listed⟩ := List.mem_flatMap.mp hv
    exact List.mem_dedup.mpr (belongs listed).2

def reply (k : Nat) (src current : List Query) (q : Query) : Status :=
  factor k q (Batch.port current q) (Batch.port src q)

def repair (k : Nat) (src current : List Query) : Query :=
  pack (current.dedup.map (fun q => Batch.summarize (q,reply k src current q)))

theorem repair_sat (k : Nat) (src current : List Query) :
    Satisfiable (repair k src current) ↔ Satisfiable (pack current) :=
  Batch.pack_summarize_sat current (reply k src current) (fun hit a => factor_exact hit a)

def finishPrior (k : Nat) (src current : List Query) : Option Bool :=
  (Batch.finish k (pack current)).orElse fun _ => Batch.finish k (History.repair k src current)

def solve (k : Nat) (qs : List Query) : Option Bool :=
  let current := History.first k qs
  (finishPrior k qs current).orElse fun _ => Batch.finish k (repair k qs current)

theorem solve_retains {k : Nat} {qs : List Query} {b : Bool}
    (old : History.solve k qs = some b) : solve k qs = some b := by
  change finishPrior k qs (History.first k qs) = some b at old
  simp [solve,old]

theorem solve_exact {k : Nat} {qs : List Query} {b : Bool}
    (hit : solve k qs = some b) : b = true ↔ Satisfiable (pack qs) := by
  cases prior : finishPrior k qs (History.first k qs) with
  | some yes =>
    have same : yes = b := by simpa [solve,prior] using hit
    subst b
    exact History.solve_exact prior
  | none =>
    have next : Batch.finish k (repair k qs (History.first k qs)) = some b := by
      simpa [solve,prior] using hit
    exact (Batch.finish_exact next).trans
      ((repair_sat k qs (History.first k qs)).trans (Batch.reduced_sat k qs))

def solveRaw (k : Nat) (fs : List (CNF Nat)) : Option Bool :=
  solve k (fs.map extract)

theorem solveRaw_exact {k : Nat} {fs : List (CNF Nat)} {out : Bool}
    (found : solveRaw k fs = some out) : out = true ↔ CNF.Satisfiable fs.flatten := by
  rw [solve_exact found]
  apply exists_congr
  intro a
  change Partition.Holds (pack (fs.map extract)) a ↔ CNF.eval a fs.flatten = true
  rw [Partition.pack_exact]
  simp only [List.forall_mem_map,extract_exact]
  constructor
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨f,hf,listed⟩ := List.mem_flatten.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (all f hf) c listed
  · intro valid f hf
    exact (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp valid c (List.mem_flatten.mpr ⟨f,hf,hc⟩)

def solveWith (k : Nat) (f : CNF Nat) (fs : List (CNF Nat)) : Option Bool :=
  if Batch.sameRows f fs.flatten then solveRaw k fs else none

theorem solveWith_exact {k : Nat} {f : CNF Nat} {fs : List (CNF Nat)} {out : Bool}
    (hit : solveWith k f fs = some out) : out = true ↔ f.Satisfiable := by
  by_cases same : Batch.sameRows f fs.flatten = true
  · have accepted : solveRaw k fs = some out := by simpa [solveWith,same] using hit
    have membership := (Batch.sameRows_exact _ _).mp same
    refine (solveRaw_exact accepted).trans (exists_congr fun a => ?_)
    simp only [CNF.eval_eq_true_iff]
    exact ⟨fun passed r listed => passed r ((membership r).mp listed),
      fun passed r listed => passed r ((membership r).mpr listed)⟩
  · simp [solveWith,same] at hit

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Components
