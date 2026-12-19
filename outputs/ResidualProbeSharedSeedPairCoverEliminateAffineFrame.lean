import ResidualProbeSharedSeedPairCoverEliminateTernaryStabilizer
import ResidualAffineSharedEliminationUpdateNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineFrame

open Cslib.Logic.PL Cslib.Complexity
open Stabilizer (Bits Truth words get dot key sample truth word_mem sample_key)

set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

abbrev Names := List Nat
abbrev Marks := Bits × Bool

def allowedEquation (t : Truth) (e : Marks) : Bool :=
  words.all fun w => !get t w || dot e.1 w == e.2

def equations (t : Truth) : List Marks :=
  (words.flatMap fun w => [(w,false),(w,true)]).filter (allowedEquation t)

def encode (scope : Names) (e : Marks) : AffineEquation Nat := ⟨key scope e.1,e.2⟩

def hull (t : Table) : XORSAT.System := (equations (truth t)).map (encode t.1)

def register (v : Nat) : AffineEquation Nat := ⟨[v,v],false⟩

def frame (ts : Network) : XORSAT.System := (names ts).map register ++ ts.flatMap hull

abbrev Tape := AffineSharedElimination.Update.Stage

def prepareFrame (es : XORSAT.System) : Tape :=
  AffineSharedElimination.Update.install (AffineSharedElimination.Update.prepare es) []

def prepare (ts : Network) : Tape := prepareFrame (frame ts)

def conditions (scope key : Names) : XORSAT.System :=
  scope.map fun v => ⟨[v],key.contains v⟩

theorem projections_agree {ts : Network} {t : Table} (ht : t ∈ ts) (a : Nat → Bool) :
    read (t.1.filter a) t = read ((names ts).filter a) t := by
  unfold read
  rw [project_congr]
  intro x hx
  simp [hx,mem_names.mpr ⟨t,ht,hx⟩]

private theorem location_dot (p : Names) (i : Nat) (d : Bool) (a : Nat → Bool) :
    ((Stabilizer.location p i d).map a).sum = (d && Stabilizer.value p i a) := by
  unfold Stabilizer.location Stabilizer.value
  cases d <;> cases p[i]? <;> simp [Bool.zero_eq_false,Bool.add_eq_xor]

theorem encode_exact (scope : Names) (e : Marks) (a : Nat → Bool) :
    (encode scope e).Holds a ↔ dot e.1 (sample scope a) = e.2 := by
  simp only [AffineEquation.Holds,encode,key,List.map_append,List.sum_append,location_dot,
    Bool.add_eq_xor,dot,sample]

private theorem hull_sound {t : Table} (small : t.1.length ≤ 3) {a : Nat → Bool}
    (ok : read (t.1.filter a) t = 0) : (hull t).Holds a := by
  intro eq he
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp he
  have condition := (List.mem_filter.mp hm).2
  have eval := List.all_eq_true.mp condition (sample t.1 a) (word_mem _)
  have yep : get (truth t) (sample t.1 a) = true := by
    simp only [truth,Stabilizer.get_tabulate,sample_key small,ok,beq_self_eq_true]
  exact (encode_exact _ _ _).mpr (by simpa only [yep,Bool.not_true,Bool.false_or,beq_iff_eq] using eval)

theorem frame_sound {ts : Network} (small : Polarity.Bounded ts) {a : Nat → Bool}
    (ok : ∀ t ∈ ts,read (t.1.filter a) t = 0) : (frame ts).Holds a := by
  intro eq he
  rcases List.mem_append.mp he with pad | use
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp pad
    cases h : a v <;> simp [register,AffineEquation.Holds,h,Bool.add_eq_xor]
  · obtain ⟨t,ht,inside⟩ := List.mem_flatMap.mp use
    exact hull_sound (small t ht) (ok t ht) eq inside

theorem frame_covers {ts : Network} {t : Table} (ht : t ∈ ts) {v : Nat} (hv : v ∈ t.1) :
    v ∈ XORSAT.labels (frame ts) := by
  have pad : register v ∈ frame ts :=
    List.mem_append_left _ (List.mem_map_of_mem (mem_names.mpr ⟨t,ht,hv⟩))
  exact XORSAT.mem_labels.mpr ⟨register v,pad,by simp [register]⟩

theorem conditions_exact (scope key : Names) (a : Nat → Bool) :
    (conditions scope key).Holds a ↔ ∀ v ∈ scope,a v = key.contains v := by
  simp only [conditions,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem accepts_exact {ts : Network} {t : Table} (ht : t ∈ ts) (key : Names) :
    AffineSharedElimination.Update.accepts (prepare ts) (conditions t.1 key) = true ↔
      ∃ a : Nat → Bool,(frame ts).Holds a ∧ ∀ v ∈ t.1,a v = key.contains v := by
  have covered : AffineSharedElimination.Update.Covered (frame ts) (conditions t.1 key) := by
    intro eq used v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    exact (List.mem_singleton.mp hv).symm ▸ frame_covers ht hx
  unfold prepare prepareFrame
  rw [AffineSharedElimination.Update.accepts_exact (by simp [AffineSharedElimination.Update.Covered]) covered]
  have empty (a : Nat → Bool) : AffineSystem.Holds ([] : XORSAT.System) a := fun _ h => (List.not_mem_nil h).elim
  simp only [empty,true_and,conditions_exact]

theorem prepare_live (ts : Network) :
    AffineSharedElimination.Update.accepts (prepare ts) [] = true ↔ XORSAT.Satisfiable (frame ts) := by
  unfold prepare prepareFrame
  rw [AffineSharedElimination.Update.accepts_exact (by simp [AffineSharedElimination.Update.Covered])
    (by simp [AffineSharedElimination.Update.Covered])]
  simp [XORSAT.Satisfiable,AffineSystem.Holds]

#print axioms encode_exact
#print axioms frame_sound
#print axioms frame_covers
#print axioms accepts_exact
#print axioms prepare_live

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineFrame
