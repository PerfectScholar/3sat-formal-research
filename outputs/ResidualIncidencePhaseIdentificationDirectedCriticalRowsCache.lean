import ResidualIncidencePhaseIdentificationDirectedCriticalRows

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (assume pins_exact)
open SignedPropagationSubstitution (signedValue)
namespace OracleTable
export CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build build_poly)
end OracleTable
namespace ProbeRows
export CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure
  (prepared prepared_width prepared_forward prepared_poly)
end ProbeRows
namespace ExactRows
export CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets (check check_exact)
end ExactRows

set_option maxRecDepth 19500
set_option maxHeartbeats 2250000

abbrev Table := List (Clause' × Oracle)
abbrev Report := Literal Nat × Oracle

def keys (entries : List Job) : Rows := (entries.map Prod.snd).dedup

def packet (f : Rows) (c : Clause') : Rows := ProbeRows.prepared f (binaryRows f) c

def buildCache (f : Rows) (entries : List Job) : Table :=
  let short := binaryRows f
  (keys entries).map fun c => (c,OracleTable.build (ProbeRows.prepared f short c))

def read (t : Table) (c : Clause') : Oracle :=
  ((t.find? fun r => r.1 == c).map Prod.snd).getD (false,[])

def reports (f : Rows) : List Report :=
  let entries := jobs f
  let t := buildCache f entries
  entries.map fun j => (j.1,read t j.2)

def noWrong (o : Oracle) (x : Nat) (flip want : Bool) : Bool :=
  !ProjectedPins.Shared.check o [(x,!(signedValue want flip))]

def each (e : Rule) (r : Report) : Bool :=
  (r.1.1 != e.2.1) || noWrong r.2 e.1 e.2.2 r.1.2

def approves (entries : List Report) (e : Rule) : Bool := entries.all (each e)

theorem distinct_packets_bound {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) :
    (buildCache f (jobs f)).length ≤ 3 * f.length ∧
      ∀ c ∈ keys (jobs f),c.length ≤ 2 := by
  have cnt := (List.dedup_sublist ((jobs f).map Prod.snd)).length_le
  have total := jobs_count width
  constructor
  · change ((keys (jobs f)).map _).length ≤ _
    rw [List.length_map]
    unfold keys
    rw [List.length_map] at cnt
    omega
  · intro c hc
    obtain ⟨j,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hc)
    exact jobs_are_short width j used

private theorem lookup_map (xs : Rows) (value : Clause' → Oracle) {c : Clause'} (used : c ∈ xs) :
    read (xs.map fun s => (s,value s)) c = value c := by
  induction xs with
  | nil => simp at used
  | cons x rest ih =>
    by_cases same : x = c
    · subst x
      simp [read]
    · have later := (List.mem_cons.mp used).resolve_left (Ne.symm same)
      simpa only [read,List.map_cons,List.find?_cons,beq_eq_false_iff_ne.mpr same,ite_false] using ih later

theorem cached_exact {f : Rows} {entries : List Job} {j : Job} (used : j ∈ entries) :
    read (buildCache f entries) j.2 = OracleTable.build (packet f j.2) :=
  lookup_map (keys entries) (fun c => OracleTable.build (packet f c))
    (List.mem_dedup.mpr (List.mem_map_of_mem used))

theorem packet_width (f : Rows) (c : Clause') : ∀ r ∈ packet f c,r.length ≤ 2 :=
  ProbeRows.prepared_width (binary_frame_width f) c

theorem packet_forward {f : Rows} {c : Clause'} {a : Nat → Bool}
    (model : f.eval a = true) (pinned : c.eval a = false) : (packet f c).eval a = true := by
  have small : (binaryRows f).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1)
  exact ProbeRows.prepared_forward (binary_frame_width f) c
    (by simp [assume,CNF.eval_append,AffineCertificate.assumptions_false pinned,small]) model

theorem packet_preserves_pin {f : Rows} {c : Clause'} {a : Nat → Bool}
    (yes : (packet f c).eval a = true) : c.eval a = false := by
  unfold packet ProbeRows.prepared at yes
  dsimp only [] at yes
  rw [CNF.eval_append,Bool.and_eq_true_iff] at yes
  have anchor := yes.1
  rw [assume,CNF.eval_append,Bool.and_eq_true_iff] at anchor
  have assumed := anchor.1
  have shape : ProjectedPins.units (Contextual.denialPins c []) = AffineCertificate.assumptions c := by
    simp [ProjectedPins.units,Contextual.denialPins,AffineCertificate.assumptions,
      List.map_map,Function.comp_apply,Std.Sat.Literal.negate]
  rw [← shape,ProjectedPins.units_exact] at assumed
  exact ((Contextual.denial_exact a c []).mp assumed).1

theorem packet_exact_of_entails {f : Rows} {c : Clause'} (proved : ExactRows.check f (packet f c) = true)
    (a : Nat → Bool) :
    (packet f c).eval a = true ↔ f.eval a = true ∧ c.eval a = false :=
  ⟨fun h => ⟨(ExactRows.check_exact (packet_width f c)).mp proved a h,packet_preserves_pin h⟩,
    fun ⟨h,p⟩ => packet_forward h p⟩

private theorem noWrong_exact {p : Rows} (width : ∀ r ∈ p,r.length ≤ 2)
    (x : Nat) (flip want : Bool) : noWrong (OracleTable.build p) x flip want = true ↔
      ∀ a,p.eval a = true → signedValue (a x) flip = want := by
  have opposite (a : Nat → Bool) : a x = !(signedValue want flip) ↔
      signedValue (a x) flip ≠ want := by
    cases a x <;> cases flip <;> cases want <;> simp [signedValue]
  rw [noWrong,Bool.not_eq_true',Bool.eq_false_iff]
  refine (not_congr (pins_exact width _)).trans ?_
  constructor
  · intro no a holds
    by_contra bad
    exact no ⟨a,holds,by simpa using (opposite a).mpr bad⟩
  · rintro valid ⟨a,holds,wrong⟩
    exact ((opposite a).mp (wrong (x,!(signedValue want flip)) (by simp))) (valid a holds)

theorem approval_reads (f : Rows) (e : Rule) : approves (reports f) e = true ↔
    ∀ j ∈ jobs f,j.1.1 = e.2.1 →
      ∀ a,(packet f j.2).eval a = true → signedValue (a e.1) e.2.2 = j.1.2 := by
  unfold approves reports
  simp only [List.all_eq_true,List.forall_mem_map]
  constructor
  · intro good j used same
    have report := good j used
    change each e (j.1,read (buildCache f (jobs f)) j.2) = true at report
    rw [cached_exact used] at report
    have hit : noWrong (OracleTable.build (packet f j.2)) e.1 e.2.2 j.1.2 = true := by
      simpa [each,same] using report
    exact (noWrong_exact (packet_width f j.2) ..).mp hit
  · intro law j used
    rw [cached_exact used]
    by_cases same : j.1.1 = e.2.1
    · have hit := (noWrong_exact (packet_width f j.2) ..).mpr (law j used same)
      simp [each,same,hit]
    · simp [each,same]

theorem approval_safe {f : Rows} {e : Rule} (hit : approves (reports f) e = true) : Safe f e := by
  apply (safe_exact f e).mpr
  intro j used same a model pins
  exact (approval_reads f e).mp hit j used same a (packet_forward model pins)

theorem approval_exact_if_packets_entail {f : Rows} {e : Rule}
    (ready : ∀ j ∈ jobs f,j.1.1 = e.2.1 → ExactRows.check f (packet f j.2) = true) :
    approves (reports f) e = true ↔ Safe f e := by
  refine ⟨approval_safe,?_⟩
  intro good
  apply (approval_reads f e).mpr
  intro j used same a model
  obtain ⟨full,pins⟩ := (packet_exact_of_entails (ready j used same) a).mp model
  exact (safe_exact f e).mp good j used same a full pins

#print axioms distinct_packets_bound
#print axioms cached_exact
#print axioms packet_exact_of_entails
#print axioms approval_reads
#print axioms approval_safe
#print axioms approval_exact_if_packets_entail

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows
