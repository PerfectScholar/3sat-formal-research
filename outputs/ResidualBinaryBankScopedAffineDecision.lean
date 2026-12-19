import ResidualBinaryBankScopedAffine
import ResidualBinaryBankDenialFeedbackDecision

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input)

set_option maxHeartbeats 1100000
set_option maxRecDepth 12500

abbrev Shared := List Entry × XORSAT.System

def banks (shared : Shared) (p : Input) : Banks := TernaryTriples.withFrame (frame shared.1 shared.2 p.2) p

def book (f : CNF Nat) : Shared := (cache f,AffineCertificate.extract f)

abbrev ownBanks (p : Input) := banks (book p.1) p

theorem ownBanks_size (p : Input) : (ownBanks p).length ≤ 4 := by
  simp [ownBanks,banks,TernaryTriples.withFrame,JointPivot.pool]

theorem ownBanks_width {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3) :
    ∀ g ∈ ownBanks p,∀ r ∈ g,r.length ≤ 2 := by
  intro g used r row
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
  exact (List.mem_append.mp row).elim (frame_width p r) (localBank_width wide hb r)

theorem ownBanks_refines (p : Input) (a : Nat → Bool) : Models (ownBanks p) a ↔
    Models (Feedback.ownBanks p) a ∧ (frame (cache p.1) (AffineCertificate.extract p.1) p.2).eval a = true := by
  rw [ownBanks,banks,TernaryTriples.withFrame_model,Feedback.ownBanks,Feedback.banks,TernaryTriples.withFrame_model]
  exact ⟨fun ⟨new,localModel⟩ => ⟨⟨(CNF.eval_eq_true_iff ..).mpr fun q h =>
    (CNF.eval_eq_true_iff ..).mp new q (frame_covers h),localModel⟩,new⟩,
    fun ⟨⟨_,localModel⟩,new⟩ => ⟨new,localModel⟩⟩

theorem recognition_extends {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (old : exactCheck (Feedback.ownBanks p) = true) : exactCheck (ownBanks p) = true := by
  have closed := (exactCheck_iff_majority (Feedback.ownBanks_size p) (Feedback.ownBanks_width wide)).mp old
  apply (exactCheck_iff_majority (ownBanks_size p) (ownBanks_width wide)).mpr
  intro a b c ha hb hc
  obtain ⟨oldA,fa⟩ := (ownBanks_refines p a).mp ha
  obtain ⟨oldB,fb⟩ := (ownBanks_refines p b).mp hb
  obtain ⟨oldC,fc⟩ := (ownBanks_refines p c).mp hc
  exact (ownBanks_refines p _).mpr ⟨closed a b c oldA oldB oldC,
    BinaryCoreSummary.widthTwo_majority _ (frame_width p) a b c fa fb fc⟩

def projectWith (shared : Shared) (p : Input) : Option (CNF Nat) :=
  (summary (banks shared p)).map (finish p)

def decideWith (shared : Shared) (p : Input) : Option Bool :=
  (projectWith shared p).bind TwoTerminal.finishBinary

theorem projection_exact {p : Input} {out : CNF Nat}
    (wide : ∀ r ∈ p.1,r.length ≤ 3) (hit : projectWith (book p.1) p = some out) (a : Nat → Bool) :
    out.eval a = true ↔ (PairProjection.project p).eval a = true := by
  obtain ⟨g,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size p) (ownBanks_width wide) chosen
  rw [finish_exact thin a,meaning a,ownBanks,banks,TernaryTriples.withFrame_model,PairProjection.project,
    CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨⟨_,localModel⟩,outer⟩ => ⟨outer,localModel⟩,
    fun ⟨outer,localModel⟩ => ⟨⟨frame_sound outer,localModel⟩,outer⟩⟩

theorem project_sat {p : Input} {out : CNF Nat} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (hit : projectWith (book p.1) p = some out) : out.Satisfiable ↔ p.1.Satisfiable :=
  (exists_congr (projection_exact wide hit)).trans (PairProjection.project_sat p)

theorem decideWith_sound {p : Input} {b : Bool} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (hit : decideWith (book p.1) p = some b) : b = true ↔ p.1.Satisfiable := by
  obtain ⟨out,projected,chosen⟩ := Option.bind_eq_some_iff.mp hit
  exact (TwoTerminal.finishBinary_sound chosen).trans (project_sat wide projected)

def scan (f : CNF Nat) (shared : Shared) : Option Bool :=
  (PairUniversalErase.pairs f).findSome? fun ends => decideWith shared (f,ends)

theorem scan_sound {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) {b : Bool}
    (hit : scan f (book f) = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,answer,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact decideWith_sound wide answer

def probeWith (f : CNF Nat) (sys : XORSAT.System) : Option Bool :=
  if !XORSAT.solve sys then some false
  else if EUThreeSAT.syntaxCheck f then scan f (cache f,sys) else none

def probe (f : CNF Nat) : Option Bool := probeWith f (AffineCertificate.extract f)

def solve (f : CNF Nat) : Option Bool := (probe f).orElse fun _ => Feedback.solve f

theorem probe_sound {f : CNF Nat} {b : Bool} (hit : probe f = some b) : b = true ↔ f.Satisfiable := by
  unfold probe probeWith at hit
  split at hit
  · next rejected =>
    have no := AffineCertificate.reject_sound rejected
    cases Option.some.inj hit
    simp [no]
  · split at hit
    · next shape => exact scan_sound (fun r hr => ((EUThreeSAT.syntaxCheck_iff _).mp shape r hr).1.le) hit
    · contradiction

theorem solve_sound {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : probe f with
  | none => exact Feedback.solve_sound (by simpa [solve,prior] using hit)
  | some _ => exact probe_sound (by simpa [solve,prior] using hit)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : Feedback.solve f = some b) : solve f = some b := by
  cases prior : probe f with
  | none => simpa [solve,prior] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr ((probe_sound prior).trans (Feedback.solve_sound old).symm)
    simp [solve,prior,same]

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine
