import ResidualCyclicWindowDegreeTwoBatch
import ResidualPairThreeBoundaryProfile

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeThreeGroup

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors (adjacent)
open DegreeTwoBatch (extend extend_congr independent_exact keys mem_keys neighbor_iff)
open ProjectionWidth.RelativeBorder (Border Phase Distinct WidthTwo phases phaseOf patch
  mem_phases hull hull_width evalTable)
open PairProjection.ThreeBoundary (assignment compile_eval uncovered wide_count_lower)

set_option maxHeartbeats 6500000

def degreeThreeKeys (f : Formula) : List (List Nat) :=
  keys f (f.distinctVars.filter fun v => decide ((neighborNames f v).length = 3))

def bucket (f : Formula) (ks : List Nat) : List Nat :=
  f.distinctVars.filter fun v => neighborNames f v == ks

theorem mem_bucket {f : Formula} {ks : List Nat} {v : Nat} :
    v ∈ bucket f ks ↔ v ∈ f.distinctVars ∧ neighborNames f v = ks := by
  simp [bucket]

def border (ks : List Nat) : Border := (ks.getD 0 0,ks.getD 1 0,ks.getD 2 0)

theorem valid_key {f : Formula} {ks : List Nat} (indexed : ks ∈ degreeThreeKeys f) :
    ks.length = 3 ∧ ks.Nodup ∧ bucket f ks ≠ [] := by
  obtain ⟨v,hv,same⟩ := mem_keys.mp indexed
  obtain ⟨live,count⟩ := List.mem_filter.mp hv
  have inside := mem_bucket.mpr ⟨live,same⟩
  exact ⟨same ▸ of_decide_eq_true count,
    same ▸ (CNF.nodup_distinctVars f).filter _,fun h => by simp [h] at inside⟩

private theorem no_self (f : Formula) (v : Nat) : v ∉ neighborNames f v :=
  fun h => (CommonNeighbors.adjacent_iff.mp (neighbor_iff.mp h)).1 rfl

theorem bucket_independent {f : Formula} {ks : List Nat} {v w : Nat}
    (hv : v ∈ bucket f ks) (hw : w ∈ bucket f ks) : adjacent f v w ≠ true := by
  intro h
  have reg : w ∈ neighborNames f v := neighbor_iff.mpr h
  rw [(mem_bucket.mp hv).2,← (mem_bucket.mp hw).2] at reg
  exact no_self f w reg

theorem border_names {ks : List Nat} (size : ks.length = 3) : ProjectionWidth.RelativeBorder.names (border ks) = ks := by
  rcases ks with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨t,ts⟩⟩⟩⟩ <;> simp_all [border,ProjectionWidth.RelativeBorder.names]

theorem border_distinct {ks : List Nat} (size : ks.length = 3) (unique : ks.Nodup) :
    Distinct (border ks) := by
  rw [← border_names size] at unique
  simpa [ProjectionWidth.RelativeBorder.names,Distinct,and_assoc] using unique

def states (f : Formula) (ks : List Nat) : List Phase :=
  let e := border ks
  (phases.filter fun s => (bucket f ks).all fun v => extend f v (assignment e s))


def localStates (f : Formula) (ks : List Nat) (v : Nat) : List Phase :=
  phases.filter fun s => extend f v (assignment (border ks) s)

def separateHulls (f : Formula) (ks : List Nat) : Formula :=
  (bucket f ks).flatMap fun v => hull (border ks) (localStates f ks v)

theorem separate_hulls_subset (f : Formula) (ks : List Nat) :
    separateHulls f ks ⊆ hull (border ks) (states f ks) := by
  intro r hr
  obtain ⟨v,hv,fromLocal⟩ := List.mem_flatMap.mp hr
  obtain ⟨allowed,holds⟩ := List.mem_filter.mp fromLocal
  refine List.mem_filter.mpr ⟨allowed,List.all_eq_true.mpr ?_⟩
  intro s hs
  have passes := (List.mem_filter.mp hs).2
  have member : s ∈ localStates f ks v :=
    List.mem_filter.mpr ⟨mem_phases s,List.all_eq_true.mp passes v hv⟩
  exact List.all_eq_true.mp holds s member

private theorem assignment_agrees {e : Border} (distinct : Distinct e) (a : Nat → Bool)
    {v : Nat} (hv : v ∈ ProjectionWidth.RelativeBorder.names e) : assignment e (phaseOf e a) v = a v := by
  rcases distinct with ⟨xy,xz,yz⟩
  simp only [ProjectionWidth.RelativeBorder.names,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;>
    simp [assignment,patch,phaseOf,Function.update_of_ne xy.symm,
      Function.update_of_ne xz.symm,Function.update_of_ne yz.symm]

theorem states_exact {f : Formula} {ks : List Nat} (size : ks.length = 3) (unique : ks.Nodup)
    (a : Nat → Bool) : phaseOf (border ks) a ∈ states f ks ↔ ∀ v ∈ bucket f ks,extend f v a = true := by
  simp only [states,List.mem_filter,mem_phases,true_and,List.all_eq_true]
  have same (v : Nat) (hv : v ∈ bucket f ks) :
      extend f v (assignment (border ks) (phaseOf (border ks) a)) = extend f v a := by
    apply extend_congr
    intro w hw
    rw [(mem_bucket.mp hv).2,← border_names size] at hw
    exact assignment_agrees (border_distinct size unique) a hw
  exact ⟨fun h v hv => (same v hv).symm.trans (h v hv),fun h v hv => (same v hv).trans (h v hv)⟩

def missing (e : Border) (pos : List Phase) (rows : Formula) : List Phase :=
  phases.filter fun s => !pos.contains s && evalTable e s rows

def offer (f : Formula) (ks : List Nat) : Option Formula :=
  let e := border ks
  let pos := states f ks
  let rows := hull e pos
  if (missing e pos rows).isEmpty then
    some (TwoTerminal.outsideRows f (bucket f ks) ++ rows)
  else none

theorem offer_eq_some {f out : Formula} {ks : List Nat} :
    offer f ks = some out ↔ uncovered (border ks) (states f ks) = [] ∧
      out = TwoTerminal.outsideRows f (bucket f ks) ++ hull (border ks) (states f ks) := by
  unfold offer
  change (if (uncovered (border ks) (states f ks)).isEmpty then _ else none) = some out ↔ _
  split
  · rename_i empty
    have nil := List.isEmpty_iff.mp empty
    simp [nil,eq_comm]
  · rename_i nonempty
    have notNil : uncovered (border ks) (states f ks) ≠ [] := fun h => nonempty (List.isEmpty_iff.mpr h)
    simp [notNil]

private theorem hull_exact {e : Border} {pos : List Phase} (empty : uncovered e pos = [])
    (a : Nat → Bool) : (hull e pos).eval a = true ↔ phaseOf e a ∈ pos := by
  simpa only [PairProjection.ThreeBoundary.compile,empty,List.map_nil,List.append_nil] using compile_eval e pos a

theorem offer_projection {f out : Formula} {ks : List Nat} (indexed : ks ∈ degreeThreeKeys f)
    (found : offer f ks = some out) (a : Nat → Bool) :
    out.eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ bucket f ks,b v = a v) ∧ f.eval b = true := by
  obtain ⟨size,unique,_⟩ := valid_key indexed
  obtain ⟨empty,rfl⟩ := offer_eq_some.mp found
  exact independent_exact a (fun _ _ => bucket_independent)
    ((hull_exact empty a).trans (states_exact size unique a))

theorem offer_binary_iff {f : Formula} {ks : List Nat} (indexed : ks ∈ degreeThreeKeys f) :
    (∃ out,offer f ks = some out) ↔
      ∃ rows,WidthTwo (border ks) rows ∧
        ∀ a : Nat → Bool, rows.eval a = true ↔ ∀ v ∈ bucket f ks,extend f v a = true := by
  obtain ⟨size,unique,_⟩ := valid_key indexed
  constructor
  · rintro ⟨out,found⟩
    have empty := (offer_eq_some.mp found).1
    exact ⟨_,hull_width (border ks) (states f ks),fun a => (hull_exact empty a).trans (states_exact size unique a)⟩
  · rintro ⟨rows,width,rep⟩
    have exactRel (a : Nat → Bool) := (rep a).trans (states_exact size unique a).symm
    have cost := wide_count_lower (border_distinct size unique) (fun r hr => (width r hr).2) exactRel
    have noWide : PairProjection.ThreeBoundary.wide rows = [] := List.filter_eq_nil_iff.mpr
      (fun r hr => by simp [not_lt.mpr (width r hr).1])
    rw [noWide,List.length_nil] at cost
    exact ⟨_,offer_eq_some.mpr ⟨List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cost),rfl⟩⟩

theorem offer_names {f out : Formula} {ks : List Nat} {v : Nat}
    (indexed : ks ∈ degreeThreeKeys f) (found : offer f ks = some out) (used : v ∈ out.distinctVars) :
    v ∈ f.distinctVars ∧ v ∉ bucket f ks := by
  obtain ⟨w,hw,same⟩ := mem_keys.mp indexed
  obtain ⟨size,_,_⟩ := valid_key indexed
  obtain ⟨_,rfl⟩ := offer_eq_some.mp found
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_append.mp hr with outside | emitted
  · obtain ⟨inF,away⟩ := TwoTerminal.mem_outside.mp outside
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,inF,s,hl⟩),away (v,s) hl⟩
  · have boundary := (hull_width _ _ r emitted).2 (v,s) hl
    rw [border_names size] at boundary
    have n : v ∈ neighborNames f w := same.symm ▸ boundary
    exact ⟨(List.mem_filter.mp n).1,fun hv =>
      no_self f v ((mem_bucket.mp hv).2.symm ▸ boundary)⟩

def next (f : Formula) : Option Formula :=
  (degreeThreeKeys f).findSome? (offer f)

theorem next_some {f g : Formula} (found : next f = some g) :
    ∃ ks ∈ degreeThreeKeys f,offer f ks = some g :=
  List.exists_of_findSome?_eq_some found

theorem next_exact {f g : Formula} (found : next f = some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨ks,used,got⟩ := next_some found
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (offer_projection used got a).mp ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(offer_projection used got a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

theorem next_decreases {f g : Formula} (found : next f = some g) :
    g.distinctVars.length < f.distinctVars.length := by
  obtain ⟨ks,used,got⟩ := next_some found
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (valid_key used).2.2
  have unique : (v :: g.distinctVars).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (offer_names used got h).2 hv,CNF.nodup_distinctVars _⟩
  have subset : v :: g.distinctVars ⊆ f.distinctVars := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | rest
    · exact (mem_bucket.mp hv).1
    · exact (offer_names used got rest).1
  have cap := unique.length_le_of_subset subset
  simpa only [List.length_cons,Nat.succ_le_iff] using cap

theorem next_none_iff (f : Formula) :
    next f = none ↔ ∀ ks ∈ degreeThreeKeys f,
      ¬ ∃ rows,WidthTwo (border ks) rows ∧
        ∀ a : Nat → Bool,rows.eval a = true ↔ ∀ v ∈ bucket f ks,extend f v a = true := by
  rw [next,List.findSome?_eq_none_iff]
  apply forall₂_congr
  intro ks used
  rw [← offer_binary_iff used]
  cases offer f ks <;> simp

#print axioms independent_exact
#print axioms bucket_independent
#print axioms separate_hulls_subset
#print axioms offer_projection
#print axioms offer_binary_iff
#print axioms next_exact
#print axioms next_decreases
#print axioms next_none_iff

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeThreeGroup
