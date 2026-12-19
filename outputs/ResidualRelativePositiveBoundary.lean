import ResidualPositiveBoundaryNative
import ResidualProjectedPinsSharedOracleNative

/-! Normalize a packet to its least feasible assignment on the packet support. -/
namespace CanonicalResidual.RelativePositiveBoundary

open Cslib.Logic.PL
open PositiveBoundary (Packets names corner)
open SameScopeTrim (Names)
open BoundaryStates (MajorityClosed majority)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)

def units (p : Names) : Clause Nat := p.map (·,true)

def pins (ns p : Names) : Clause Nat := ns.map fun v => (v,corner p v)

def least (oracle : Oracle) (ns p : Names) : Names :=
  ns.filter fun v => !(ProjectedPins.Shared.check oracle ((v,false) :: units p))

def feasible (oracle : Oracle) (ps : Packets) : Packets :=
  ps.filter fun p => ProjectedPins.Shared.check oracle (units p)

def minima (oracle : Oracle) (ns : Names) (ps : Packets) : Packets :=
  (feasible oracle ps).map (least oracle ns)

def normalizeWith (oracle : Oracle) (ns : Names) (ps : Packets) : Option Packets :=
  let candidates := minima oracle ns ps
  if candidates.all (fun p => ProjectedPins.Shared.check oracle (pins ns p)) then
    some candidates
  else none

def normalize (base : CNF Nat) (ps : Packets) : Option Packets :=
  normalizeWith (build base) (names ps) ps

def compile (base : CNF Nat) (ps : Packets) : Option (CNF Nat) :=
  (normalize base ps).bind PositiveBoundary.compile

set_option maxHeartbeats 1800000

private theorem check_exact {base : CNF Nat} (thin : ProjectedPins.Binary base) (ps : Clause Nat) :
    ProjectedPins.Shared.check (build base) ps = true ↔
      ∃ a : Nat → Bool, base.eval a = true ∧ ∀ l ∈ ps,a l.1 = l.2 := by
  rw [ProjectedPins.Shared.pairwise_extend thin, ProjectedPins.viable_exact thin]

private theorem units_fit (p : Names) (a : Nat → Bool) :
    (∀ l ∈ units p,a l.1 = l.2) ↔ ∀ v ∈ p,a v = true := by
  simp only [units,List.forall_mem_map]

private theorem pins_fit (ns p : Names) (a : Nat → Bool) :
    (∀ l ∈ pins ns p,a l.1 = l.2) ↔ ∀ v ∈ ns,a v = corner p v := by
  simp only [pins,List.forall_mem_map]

private theorem used_names {ps : Packets} {p : Names} (used : p ∈ ps) : p ⊆ names ps :=
  fun _ hv => List.mem_dedup.mpr (List.mem_flatten.mpr ⟨p,used,hv⟩)

private theorem original_below (base : CNF Nat) (thin : ProjectedPins.Binary base)
    {p ns : Names} (sub : p ⊆ ns) : p ⊆ least (build base) ns p := by
  intro v used
  refine List.mem_filter.mpr ⟨sub used,?_⟩
  simp only [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,_,fits⟩ := (check_exact thin _).mp yes
  have off : a v = false := fits _ List.mem_cons_self
  have on : a v = true := (units_fit p a).mp
    (fun l hl => fits l (List.mem_cons_of_mem _ hl)) v used
  exact Bool.false_ne_true (off.symm.trans on)

private theorem least_forced (base : CNF Nat) (thin : ProjectedPins.Binary base)
    {p ns : Names} {a : Nat → Bool} (ok : base.eval a = true) (covers : ∀ v ∈ p,a v = true) :
    ∀ v ∈ least (build base) ns p,a v = true := by
  intro v used
  have no : ProjectedPins.Shared.check (build base) ((v,false) :: units p) = false := by
    simpa only [Bool.not_eq_true'] using (List.mem_filter.mp used).2
  apply Bool.eq_true_of_not_eq_false
  intro zero
  have yes := (check_exact thin ((v,false) :: units p)).mpr ⟨a,ok,by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | rest
    · exact zero
    · exact (units_fit p a).mpr covers l rest⟩
  exact Bool.false_ne_true (no.symm.trans yes)

private theorem normalize_data {base : CNF Nat} {ps qs : Packets}
    (got : normalize base ps = some qs) :
    qs = (feasible (build base) ps).map (least (build base) (names ps)) ∧
      ∀ q ∈ qs,ProjectedPins.Shared.check (build base) (pins (names ps) q) = true := by
  dsimp only [normalize,normalizeWith] at got
  by_cases pass : (minima (build base) (names ps) ps).all
      (fun p => ProjectedPins.Shared.check (build base) (pins (names ps) p)) = true
  · rw [ite_eq_left pass] at got
    obtain rfl := Option.some.inj got
    exact ⟨rfl,List.all_eq_true.mp pass⟩
  · rw [ite_eq_right pass] at got
    contradiction

theorem normalized_scope {base : CNF Nat} {ps qs : Packets} (got : normalize base ps = some qs) :
    ∀ q ∈ qs,q ⊆ names ps := by
  intro q hq
  rw [(normalize_data got).1] at hq
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
  exact fun _ hv => (List.mem_filter.mp hv).1

theorem normalized_exact {base : CNF Nat} {ps qs : Packets} (thin : ProjectedPins.Binary base)
    (got : normalize base ps = some qs) {a : Nat → Bool} (ok : base.eval a = true) :
    PositiveBoundary.Holds ps a ↔ PositiveBoundary.Holds qs a := by
  rw [(normalize_data got).1]
  constructor
  · rintro ⟨p,hp,covers⟩
    have pass := (check_exact thin (units p)).mpr ⟨a,ok,(units_fit p a).mpr covers⟩
    refine ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,pass⟩),?_⟩
    exact least_forced base thin ok covers
  · rintro ⟨q,hq,covers⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have old := (List.mem_filter.mp hp).1
    exact ⟨p,old,fun v hv => covers v (original_below base thin (used_names old) hv)⟩

theorem normalized_corners {base : CNF Nat} {ps qs : Packets} (thin : ProjectedPins.Binary base)
    (got : normalize base ps = some qs) {q : Names} (used : q ∈ qs) :
    ∃ a : Nat → Bool, base.eval a = true ∧ PositiveBoundary.Holds ps a ∧
      ∀ v ∈ names ps,a v = corner q v := by
  obtain ⟨a,ok,fits⟩ := (check_exact thin _).mp ((normalize_data got).2 q used)
  have agrees := (pins_fit _ _ a).mp fits
  refine ⟨a,ok,(normalized_exact thin got ok).mpr ⟨q,used,?_⟩,agrees⟩
  intro v hv
  exact (agrees v (normalized_scope got q used hv)).trans (List.contains_iff_mem.mpr hv)

def Realizes (base : CNF Nat) (p : Names) (a : Nat → Bool) : Prop :=
  base.eval a = true ∧ ∀ v ∈ p,a v = true

theorem normalize_domain {base : CNF Nat} (thin : ProjectedPins.Binary base) (ps : Packets) :
    (normalize base ps).isSome = true ↔
      ∀ p ∈ ps, (∃ a,Realizes base p a) →
        ∃ a,Realizes base p a ∧ ∀ b,Realizes base p b →
          ∀ v ∈ names ps,a v = true → b v = true := by
  constructor
  · intro yes p inPs live
    obtain ⟨qs,got⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨w,valid,demands⟩ := live
    have pass := (check_exact thin _).mpr ⟨w,valid,(units_fit p w).mpr demands⟩
    let q := least (build base) (names ps) p
    have inQs : q ∈ qs := by
      rw [(normalize_data got).1]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨inPs,pass⟩)
    obtain ⟨a,ha,_,agrees⟩ := normalized_corners thin got inQs
    refine ⟨a,⟨ha,fun v hv => ?_⟩,fun b hb v hv set => ?_⟩
    · exact (agrees v (used_names inPs hv)).trans
        (List.contains_iff_mem.mpr (original_below base thin (used_names inPs) hv))
    · exact least_forced base thin hb.1 hb.2 v
        (List.contains_iff_mem.mp ((agrees v hv).symm.trans set))
  · intro existsLeast
    have every : (minima (build base) (names ps) ps).all
        (fun q => ProjectedPins.Shared.check (build base) (pins (names ps) q)) = true := by
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      obtain ⟨inPs,pass⟩ := List.mem_filter.mp hp
      obtain ⟨w,valid,demands⟩ := (check_exact thin _).mp pass
      obtain ⟨a,ha,minimal⟩ := existsLeast p inPs ⟨w,valid,(units_fit p w).mp demands⟩
      apply (check_exact thin _).mpr
      refine ⟨a,ha.1,(pins_fit _ _ a).mpr ?_⟩
      intro v hv
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro set
        apply List.contains_iff_mem.mpr
        apply List.mem_filter.mpr
        refine ⟨hv,?_⟩
        simp only [Bool.not_eq_true']
        apply Bool.eq_false_iff.mpr
        intro live
        obtain ⟨b,hb,fits⟩ := (check_exact thin _).mp live
        have off : b v = false := fits _ List.mem_cons_self
        have up := (units_fit p b).mp (fun l hl => fits l (List.mem_cons_of_mem _ hl))
        exact Bool.false_ne_true (off.symm.trans (minimal b ⟨hb,up⟩ v hv set))
      · intro yes
        exact least_forced base thin ha.1 ha.2 v (List.contains_iff_mem.mp yes)
    simp only [normalize,normalizeWith,every,ite_true,Option.isSome_some]

theorem relative_majority {base : CNF Nat} {ps qs : Packets} (thin : ProjectedPins.Binary base)
    (got : normalize base ps = some qs) :
    MajorityClosed (fun a => base.eval a = true ∧ PositiveBoundary.Holds ps a) ↔
      PositiveBoundary.closed qs = true := by
  constructor
  · intro closed
    apply List.all_eq_true.mpr
    intro x hx
    apply List.all_eq_true.mpr
    intro y hy
    apply List.all_eq_true.mpr
    intro z hz
    obtain ⟨a,ma,pa,ea⟩ := normalized_corners thin got hx
    obtain ⟨b,mb,pb,eb⟩ := normalized_corners thin got hy
    obtain ⟨c,mc,pc,ec⟩ := normalized_corners thin got hz
    obtain ⟨fr,h⟩ := closed a b c ⟨ma,pa⟩ ⟨mb,pb⟩ ⟨mc,pc⟩
    obtain ⟨q,used,covers⟩ := (normalized_exact thin got fr).mp h
    apply (PositiveBoundary.covered_exact ..).mpr
    refine ⟨q,used,fun v hv => ?_⟩
    have live := normalized_scope got q used hv
    simpa only [PositiveBoundary.tri, ← ea v live, ← eb v live, ← ec v live] using covers v hv
  · intro passes a b c ha hb hc
    have fr := BinaryCoreSummary.widthTwo_majority base thin a b c ha.1 hb.1 hc.1
    refine ⟨fr,(normalized_exact thin got fr).mpr ?_⟩
    exact (PositiveBoundary.closed_exact qs).mp passes a b c
      ((normalized_exact thin got ha.1).mp ha.2)
      ((normalized_exact thin got hb.1).mp hb.2)
      ((normalized_exact thin got hc.1).mp hc.2)

theorem compile_exact {base f : CNF Nat} {ps : Packets} (thin : ProjectedPins.Binary base)
    (got : compile base ps = some f) :
    ProjectedPins.Binary f ∧ f.vars ⊆ names ps ∧
      ∀ a,base.eval a = true → (f.eval a = true ↔ PositiveBoundary.Holds ps a) := by
  obtain ⟨qs,before,last⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨width,scope,equ⟩ := PositiveBoundary.compile_exact last
  refine ⟨width,?_,fun a ok => (equ a).trans (normalized_exact thin before ok).symm⟩
  intro v hv
  have included := scope hv
  obtain ⟨q,used,inQ⟩ := List.mem_flatten.mp (List.mem_dedup.mp included)
  exact normalized_scope before q used inQ

theorem compile_domain {base : CNF Nat} {ps qs : Packets} (thin : ProjectedPins.Binary base)
    (got : normalize base ps = some qs) :
    (compile base ps).isSome = true ↔
      ∃ f : CNF Nat, ProjectedPins.Binary f ∧ ∀ a,base.eval a = true →
        (f.eval a = true ↔ PositiveBoundary.Holds ps a) := by
  constructor
  · intro yes
    obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨width,_,exactOn⟩ := compile_exact thin hf
    exact ⟨f,width,exactOn⟩
  · rintro ⟨f,width,exactOn⟩
    have cl : MajorityClosed (fun a => base.eval a = true ∧ PositiveBoundary.Holds ps a) := by
      intro a b c ha hb hc
      have fr := BinaryCoreSummary.widthTwo_majority base thin a b c ha.1 hb.1 hc.1
      exact ⟨fr,(exactOn _ fr).mp (BinaryCoreSummary.widthTwo_majority f width a b c
        ((exactOn a ha.1).mpr ha.2) ((exactOn b hb.1).mpr hb.2) ((exactOn c hc.1).mpr hc.2))⟩
    have yes := (relative_majority thin got).mp cl
    rw [compile,got]
    change (PositiveBoundary.compile qs).isSome = true
    simp only [PositiveBoundary.compile,yes,ite_true,Option.isSome_some]

end CanonicalResidual.RelativePositiveBoundary
