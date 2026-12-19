import ResidualBinaryBankTernaryTripleCache
import ResidualBinaryBankTernaryCacheDecision

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows localProjection)
open BoundaryStates (MajorityClosed)

set_option maxHeartbeats 1250000
set_option maxRecDepth 12500

def frame (pairs : List TernaryPairs.Evidence) (seeds : List Seed) (ends : Nat × Nat) : CNF Nat :=
  TernaryPairs.exterior pairs ends ++ collect seeds ends

def withFrame (base : CNF Nat) (p : Input) : Banks :=
  (JointPivot.pool p).map (base ++ ·)

def banks (pairs : List TernaryPairs.Evidence) (seeds : List Seed) (p : Input) : Banks :=
  withFrame (frame pairs seeds p.2) p

abbrev ownBanks (p : Input) := banks (TernaryPairs.catalogue p.1) (cache p.1) p

theorem withFrame_model (base : CNF Nat) (p : Input) (a : Nat → Bool) :
    Models (withFrame base p) a ↔ base.eval a = true ∧ (localProjection p).eval a = true := by
  rw [← JointPivot.pool_eval]
  constructor
  · rintro ⟨g,hg,yes⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
    rw [CNF.eval_append,Bool.and_eq_true] at yes
    exact ⟨yes.1,b,hb,yes.2⟩
  · rintro ⟨bg,b,hb,yes⟩
    exact ⟨_,List.mem_map_of_mem hb,by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨bg,yes⟩⟩

theorem ownFrame_width {p : Input} (shape : p.1.IsExactThreeDistinct) :
    ∀ r ∈ frame (TernaryPairs.catalogue p.1) (cache p.1) p.2,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact Outside.frame_width p r (TernaryPairs.exterior_subframe shape old)
  · exact (collect_width shape r new).le

theorem ownBanks_width {p : Input} (shape : p.1.IsExactThreeDistinct) :
    ∀ g ∈ ownBanks p,∀ r ∈ g,r.length ≤ 2 := by
  intro g hg r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  exact (List.mem_append.mp hr).elim (ownFrame_width shape r)
    (localBank_width (fun r used => (shape r used).1.le) hb r)

theorem ownBanks_size (p : Input) : (ownBanks p).length ≤ 4 := by
  simp [ownBanks,banks,withFrame,JointPivot.pool]

theorem ownFrame_sound {p : Input} (shape : p.1.IsExactThreeDistinct) {a : Nat → Bool}
    (outer : (outsideRows p).eval a = true) :
    (frame (TernaryPairs.catalogue p.1) (cache p.1) p.2).eval a = true := by
  rw [frame,CNF.eval_append,Bool.and_eq_true,TernaryPairs.exterior_eval shape]
  exact ⟨Outside.frame_sound p a outer,collect_sound shape outer⟩

theorem ownBanks_model {p : Input} (shape : p.1.IsExactThreeDistinct) (a : Nat → Bool) :
    Models (ownBanks p) a ↔ Models (LearnedFrame.banks p) a ∧ (collect (cache p.1) p.2).eval a = true := by
  rw [ownBanks,banks,withFrame_model,frame,CNF.eval_append,Bool.and_eq_true,TernaryPairs.exterior_eval shape,
    LearnedFrame.banks_model]
  tauto

theorem keeps_coverage {p : Input} (shape : p.1.IsExactThreeDistinct)
    (old : exactCheck (LearnedFrame.banks p) = true) : exactCheck (ownBanks p) = true := by
  have wide : ∀ r ∈ p.1, r.length ≤ 3 := fun r hr => (shape r hr).1.le
  have closed := (exactCheck_iff_majority (banks_size p) (banks_width wide)).mp old
  apply (exactCheck_iff_majority (ownBanks_size p) (ownBanks_width shape)).mpr
  intro a b c ha hb hc
  obtain ⟨oldA,learnA⟩ := (ownBanks_model shape a).mp ha
  obtain ⟨oldB,learnB⟩ := (ownBanks_model shape b).mp hb
  obtain ⟨oldC,learnC⟩ := (ownBanks_model shape c).mp hc
  exact (ownBanks_model shape _).mpr ⟨closed _ _ _ oldA oldB oldC,
    BinaryCoreSummary.widthTwo_majority _ (fun r hr => (collect_width shape r hr).le) _ _ _ learnA learnB learnC⟩

def projectWith (pairs : List TernaryPairs.Evidence) (seeds : List Seed) (p : Input) : Option (CNF Nat) :=
  (summary (banks pairs seeds p)).map (finish p)

def decideWith (pairs : List TernaryPairs.Evidence) (seeds : List Seed) (p : Input) : Option Bool :=
  (projectWith pairs seeds p).bind TwoTerminal.finishBinary

theorem projectWith_exact {p : Input} (shape : p.1.IsExactThreeDistinct) {out : CNF Nat}
    (hit : projectWith (TernaryPairs.catalogue p.1) (cache p.1) p = some out) (a : Nat → Bool) :
    out.eval a = true ↔ (PairProjection.project p).eval a = true := by
  obtain ⟨g,reads,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size p) (ownBanks_width shape) reads
  rw [finish_exact thin a,meaning a,ownBanks,banks,withFrame_model,PairProjection.project,
    CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨⟨_,localModel⟩,outer⟩ => ⟨outer,localModel⟩,
    fun ⟨outer,localModel⟩ => ⟨⟨ownFrame_sound shape outer,localModel⟩,outer⟩⟩

theorem decideWith_sound {p : Input} (shape : p.1.IsExactThreeDistinct) {b : Bool}
    (hit : decideWith (TernaryPairs.catalogue p.1) (cache p.1) p = some b) :
    b = true ↔ p.1.Satisfiable := by
  obtain ⟨g,projected,answer⟩ := Option.bind_eq_some_iff.mp hit
  exact (TwoTerminal.finishBinary_sound answer).trans
    ((exists_congr (projectWith_exact shape projected)).trans (PairProjection.project_sat p))

def scanWith (f : CNF Nat) (pairs : List TernaryPairs.Evidence) (seeds : List Seed) : Option Bool :=
  (PairUniversalErase.pairs f).findSome? fun ends => decideWith pairs seeds (f,ends)

theorem scanWith_sound {f : CNF Nat} (shape : f.IsExactThreeDistinct) {b : Bool}
    (hit : scanWith f (TernaryPairs.catalogue f) (cache f) = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,answer,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact decideWith_sound shape answer

def probe (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then scanWith f (TernaryPairs.catalogue f) (cache f) else none

theorem probe_sound {f : CNF Nat} {b : Bool} (hit : probe f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold probe at hit
  split at hit
  · next shape => exact scanWith_sound ((EUThreeSAT.syntaxCheck_iff _).mp shape) hit
  · contradiction

def solve (f : CNF Nat) : Option Bool :=
  (TernaryPairs.sharedSolve f).orElse fun _ => probe f

theorem solve_sound {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases first : TernaryPairs.sharedSolve f with
  | none => exact probe_sound (by simpa [solve,first] using hit)
  | some _ =>
    exact LearnedFrame.solve_exact (by simpa [solve,first,← TernaryPairs.sharedSolve_same f] using hit : LearnedFrame.solve f = some b)

end CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples
