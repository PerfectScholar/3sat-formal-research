import ResidualAffineDenialOrbitLocalBinaryFeedbackReplay
import ResidualProbeTransport
import ResidualTrailRestriction

/-! A checked shortening trace transports along an injective variable
renaming, so disjoint copies can share the same checked trace. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback

open Cslib.Logic.PL

set_option maxHeartbeats 950000

def Move.relabel (name : Nat → Nat) (m : Move) : Move :=
  ⟨Prod.map name id m.a,Prod.map name id m.b,Prod.map name id m.c,m.choice⟩

private theorem source_relabel (name : Nat → Nat) (m : Move) :
    (m.relabel name).source = m.source.relabel name := rfl

private theorem head_relabel (name : Nat → Nat) (m : Move) :
    (m.relabel name).head = m.head.relabel name := by
  obtain ⟨a,b,c,i⟩ := m
  fin_cases i <;> rfl

private theorem requires_relabel (name : Nat → Nat) (m : Move) :
    (m.relabel name).requires = m.requires.relabel name := by
  obtain ⟨a,b,c,i⟩ := m
  fin_cases i <;> rfl

private theorem scan_relabel {f : CNF Nat} (yes : Probe.scan 0 f = true)
    {name : Nat → Nat} (inj : Function.Injective name) : Probe.scan 0 (f.relabel name) = true :=
  Probe.trace_scan 0 _ ((Probe.scan_trace 0 f yes).relabel name inj)

private theorem start_relabel (name : Nat → Nat) (f : CNF Nat) :
    (LocalBinary.start (f.relabel name)).1 = (LocalBinary.start f).1.relabel name := by
  simp only [LocalBinary.start,CNF.relabel,List.filter_map,Function.comp_def,LocalBinary.isBinary,
    Clause.relabel,List.length_map]
  rfl

private theorem walk_relabel {name : Nat → Nat} (inj : Function.Injective name) {f b done : CNF Nat}
    {steps : List Move} (yes : walk f b steps = some done) :
    walk (f.relabel name) (b.relabel name) (steps.map (Move.relabel name)) = some (done.relabel name) := by
  induction steps generalizing b with
  | nil =>
    have same : b = done := Option.some.inj yes
    exact congrArg (fun x : CNF Nat => some (x.relabel name)) same
  | cons step rest ih =>
    unfold walk at yes
    split at yes
    · rename_i check
      obtain ⟨seen,cert⟩ := Bool.and_eq_true_iff.mp check
      have seen' : (f.relabel name).contains (step.relabel name).source = true :=
        List.contains_iff_mem.mpr (source_relabel name step ▸
          List.mem_map_of_mem (f := fun r : Clause Nat => r.relabel name) (List.contains_iff_mem.mp seen))
      have cert' : Probe.scan 0 (b.relabel name ++ (step.relabel name).requires) = true := by
        simpa only [requires_relabel,CNF.relabel,List.map_append] using scan_relabel cert inj
      simp only [List.map_cons,walk,seen',cert',Bool.true_and,ite_true,head_relabel]
      exact ih yes
    · contradiction

theorem replay_relabel {name : Nat → Nat} (inj : Function.Injective name) {f : CNF Nat}
    {steps : List Move} {pivot : Nat} (hit : replay f steps pivot = true) :
    replay (f.relabel name) (steps.map (Move.relabel name)) (name pivot) = true := by
  unfold replay at hit ⊢
  cases h : walk f (LocalBinary.start f).1 steps with
  | none => simp [h] at hit
  | some b =>
    simp only [h,Bool.and_eq_true] at hit
    rw [start_relabel,walk_relabel inj h]
    exact Bool.and_eq_true_iff.mpr
      ⟨by rw [TrailRestriction.restrict_relabel inj]; exact scan_relabel hit.1 inj,
       by rw [TrailRestriction.restrict_relabel inj]; exact scan_relabel hit.2 inj⟩

#print axioms replay_relabel

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
