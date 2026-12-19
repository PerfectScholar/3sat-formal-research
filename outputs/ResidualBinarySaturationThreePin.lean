import ResidualAffineDenialOrbitLocalBinaryFeedback
import ResidualProbeLinearSeedSchedule

/-! A three-name cut rejects only when both signs of all three names have
been covered by the existing sound local binary checker. -/
namespace CanonicalResidual.LocalBinary.ThreePin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection
  (orderedPairs mem_orderedPairs orderedPairs_poly)
open CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback
  (rejectCore rejectCore_poly core_sound core_monotone)
open CanonicalResidual.Probe.SupportClosure.LinearSeeds (restrictList_mono)

set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

abbrev Scope := Nat × Nat × Nat
abbrev Bits := Bool × Bool × Bool

def readings : List Bits :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
    (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem readings_complete (b : Bits) : b ∈ readings := by
  obtain ⟨x,y,z⟩ := b
  cases x <;> cases y <;> cases z <;> decide

def pins (s : Scope) (b : Bits) : Clause Nat := [(s.1,b.1),(s.2.1,b.2.1),(s.2.2,b.2.2)]

def rejectsOn (f : CNF Nat) (s : Scope) (b : Bits) : Bool := rejectCore (f.restrictList (pins s b))

def rejectsAt (f : CNF Nat) (s : Scope) : Bool :=
  (decide (s.1 < s.2.1) && decide (s.2.1 < s.2.2)) && readings.all (rejectsOn f s)

def rejects (f : CNF Nat) : Bool :=
  let names := f.distinctVars
  (orderedPairs names).any fun p => names.any fun z => rejectsAt f (p.1,p.2,z)

def run (f : CNF Nat) : Option Bool :=
  if rejects f then some false else
    CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.run f

theorem rejectsOn_mono {f g : CNF Nat} (included : f ⊆ g) {s : Scope} {b : Bits}
    (hit : rejectsOn f s b = true) : rejectsOn g s b = true :=
  core_monotone (restrictList_mono included (pins s b)) hit

theorem rejectsAt_iff (f : CNF Nat) (s : Scope) :
    rejectsAt f s = true ↔ s.1 < s.2.1 ∧ s.2.1 < s.2.2 ∧ ∀ b, rejectsOn f s b = true := by
  simp only [rejectsAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h b => h b (readings_complete b),fun h b _ => h b⟩

theorem rejectsAt_sound {f : CNF Nat} {s : Scope} (hit : rejectsAt f s = true) : ¬ f.Satisfiable := by
  obtain ⟨ab,bc,refutes⟩ := (rejectsAt_iff f s).mp hit
  rintro ⟨a,fit⟩
  let b : Bits := (a s.1,a s.2.1,a s.2.2)
  have distinct : ((pins s b).map Prod.fst).Nodup := by
    simp [pins,ab.ne,bc.ne,(ab.trans bc).ne]
  apply core_sound (refutes b) ((CNF.satisfiable_restrictList_iff f distinct).mpr ⟨a,?_,fit⟩)
  intro l hl
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

theorem rejects_of_scope {f : CNF Nat} {s : Scope}
    (x : s.1 ∈ f.distinctVars) (y : s.2.1 ∈ f.distinctVars) (z : s.2.2 ∈ f.distinctVars)
    (hit : rejectsAt f s = true) : rejects f = true := by
  have order := ((rejectsAt_iff f s).mp hit).1
  exact List.any_eq_true.mpr ⟨(s.1,s.2.1),mem_orderedPairs.mpr ⟨x,y,order⟩,
    List.any_eq_true.mpr ⟨s.2.2,z,hit⟩⟩

theorem rejects_sound {f : CNF Nat} (hit : rejects f = true) : ¬ f.Satisfiable := by
  obtain ⟨p,_,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨z,_,atScope⟩ := List.any_eq_true.mp yes
  exact rejectsAt_sound atScope

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i found
    obtain rfl := (Option.some.inj hit).symm
    simp [rejects_sound found]
  · exact CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.run_exact hit

theorem run_retains {f : CNF Nat} {b : Bool}
    (hit : CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.run f = some b) :
    run f = some b := by
  cases h : rejects f with
  | false => simp [run,h,hit]
  | true =>
    have verdict : b = false := Bool.eq_false_iff.mpr (fun yes => rejects_sound h
      ((CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.run_exact hit).mp yes))
    simp [run,h,verdict]

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPair N N
private abbrev S := encPair N (encPair N N)
private abbrev W := encPair B (encPair B B)
private abbrev R := BatchBinary.encRow

private theorem pins_poly :
    ComputableInPolyTime (fun p : Scope × Bits => pins p.1 p.2) (encPair S W) R := by
  let s := fst S W
  let b := snd S W
  exact cons' (s.fst'.prod b.fst') (cons' (s.snd'.fst'.prod b.snd'.fst')
    (cons' (s.snd'.snd'.prod b.snd'.snd') (const [])))

private theorem rejectsOn_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Scope) × Bits => rejectsOn p.1.1 p.1.2 p.2)
      (encPair (encPair C S) W) B := by
  let q := fst (encPair C S) W
  let ps := pins_poly.comp (q.snd'.prod (snd (encPair C S) W))
  exact rejectCore_poly.comp (SemanticSupport.FloodClosure.restrictList_poly.comp (q.fst'.prod ps))

private theorem rejectsAt_poly :
    ComputableInPolyTime (fun p : CNF Nat × Scope => rejectsAt p.1 p.2) (encPair C S) B := by
  let s := snd C S
  let first := binary_lt' s.fst' s.snd'.fst'
  let second := binary_lt' s.snd'.fst' s.snd'.snd'
  exact bool_and' (bool_and' first second)
    (allWithInput (encA := W) (const readings) rejectsOn_poly)

attribute [local irreducible] rejectsAt in
theorem rejects_poly : ComputableInPolyTime rejects C B := by
  let names : ComputableInPolyTime CNF.distinctVars C (encList N) :=
    CNF.computableInPolyTime_distinctVars encNat
  let D := encPair C P
  let q := fst D N
  have assemble : ComputableInPolyTime (fun p : (CNF Nat × (Nat × Nat)) × Nat =>
        (p.1.1,(p.1.2.1,p.1.2.2,p.2))) (encPair D N) (encPair C S) :=
    q.fst'.prod (q.snd'.fst'.prod (q.snd'.snd'.prod (snd D N)))
  have tail : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) =>
        p.1.distinctVars.any fun z => rejectsAt p.1 (p.2.1,p.2.2,z)) D B :=
    anyWithInput (encA := N) (test := fun (p : CNF Nat × (Nat × Nat)) (z : Nat) => rejectsAt p.1 (p.2.1,p.2.2,z))
      (names.comp (fst C P)) (rejectsAt_poly.comp assemble)
  exact anyWithInput (encA := P) (test := fun (f : CNF Nat) (p : Nat × Nat) =>
    f.distinctVars.any fun z => rejectsAt f (p.1,p.2,z)) (orderedPairs_poly.comp names) tail

attribute [local irreducible] rejects in
theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  rejects_poly.ite (const (some false))
    CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.BinaryFeedback.run_poly

#print axioms rejectsOn_mono
#print axioms rejectsAt_sound
#print axioms rejects_of_scope
#print axioms run_exact
#print axioms run_retains
#print axioms run_poly

end CanonicalResidual.LocalBinary.ThreePin
