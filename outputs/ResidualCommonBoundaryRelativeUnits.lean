import ResidualCommonBoundaryUnitProjection
import ResidualGuardedPrivateEnvelopeNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeUnits

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ProjectedPins.Shared (compatible check)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (check_model)
open UnitProjection (units_live units_width units_scope compatible_from_model pin_model)

set_option maxHeartbeats 1450000
set_option maxRecDepth 17000

abbrev Query := (CNF Nat × CNF Nat) × List Nat
abbrev Binary (f : CNF Nat) := ∀ r ∈ f, r.length ≤ 2
abbrev Lit := Literal Nat

def transfer (strong weak : Oracle) (l r : Lit) : Bool :=
  !(ProjectedPins.Shared.check weak [l,r]) || compatible strong l r

def checkPairs (strong weak : Oracle) (names : List Nat) : Bool :=
  let ls := BinaryCoreSummary.literals names
  ls.all (fun l => ls.all (transfer strong weak l))

def scan (strong weak : Oracle) (names : List Nat) : Bool :=
  weak.1 || (!strong.1 && checkPairs strong weak names)

def allowed (q : Query) : Oracle × CNF Nat :=
  let strong := build (q.1.1 ++ q.1.2)
  (strong,UnitProjection.units strong q.2)

def run (q : Query) : Option (CNF Nat) :=
  let s := allowed q
  let weak := build (q.1.1 ++ s.2)
  if scan s.1 weak q.2 then some s.2 else none

def Interface (base tail : CNF Nat) (names : List Nat) : Prop :=
  ∀ v ∈ base.vars, v ∈ tail.vars → v ∈ names

theorem glue {base tail : CNF Nat} {names : List Nat} (cover : Interface base tail names)
    {a : Nat → Bool} (context : base.eval a = true)
    (core : GuardedCoreProjection.Projects tail names a) :
    GuardedCoreProjection.Projects (base ++ tail) names a := by
  obtain ⟨b,body,agrees⟩ := core
  let c (v : Nat) := if v ∈ tail.vars then b v else a v
  have sameBase : base.eval c = base.eval a := CNF.eval_congr (fun v hv => by
    by_cases read : v ∈ tail.vars
    · exact (ite_eq_left read).trans (agrees v (cover v hv read))
    · exact ite_eq_right read)
  have sameTail : tail.eval c = tail.eval b := CNF.eval_congr (fun _ hv => ite_eq_left hv)
  refine ⟨c,?_,fun v hv => ?_⟩
  · rw [CNF.eval_append,Bool.and_eq_true,sameBase,sameTail]
    exact ⟨context,body⟩
  · by_cases read : v ∈ tail.vars
    · exact (ite_eq_left read).trans (agrees v hv)
    · exact ite_eq_right read

private theorem binary_append {a b : CNF Nat} (smallA : Binary a) (smallB : Binary b) :
    Binary (a ++ b) := fun r hr => (List.mem_append.mp hr).elim (smallA r) (smallB r)

private theorem kernel_sound {f : CNF Nat} (thin : Binary f) {names : List Nat} {a : Nat → Bool}
    (on : GuardedCoreProjection.Projects f names a) : (UnitProjection.units (build f) names).eval a = true := by
  obtain ⟨b,model,agree⟩ := on
  have left : (build f).1 = false :=
    Bool.eq_false_iff.mpr (fun h => (GuardImplicationTable.conflict_exact thin).mp h ⟨b,model⟩)
  exact (units_live left).mpr fun v hv =>
    compatible_from_model thin model (agree v hv) (agree v hv)

private theorem kernel_entails_unit {f : CNF Nat} {names : List Nat} {c : Clause Nat} (thin : Binary f)
    (length : c.length ≤ 1) (scope : ∀ l ∈ c, l.1 ∈ names)
    (forced : ∀ a, f.eval a = true → c.eval a = true)
    {a : Nat → Bool} (holds : (UnitProjection.units (build f) names).eval a = true) : c.eval a = true := by
  have left : (build f).1 = false := by
    cases h : (build f).1
    · rfl
    · simp [UnitProjection.units,h,CNF.eval_cons,CNF.eval_nil,Clause.eval_nil] at holds
  rcases c with _ | ⟨l,_ | ⟨r,rs⟩⟩
  · have live : f.Satisfiable := by
      by_contra no
      have dead : (build f).1 = true := (GuardImplicationTable.conflict_exact thin).mpr no
      rw [left] at dead
      contradiction
    obtain ⟨b,model⟩ := live
    exact (forced b model)
  · have covered := scope l (List.mem_singleton_self _)
    have solo := (units_live left).mp holds l.1 covered
    obtain ⟨b,model,val⟩ := pin_model thin left solo
    obtain ⟨k,hk,good⟩ := (Clause.eval_eq_true_iff ..).mp (forced b model)
    have eq : k = l := List.mem_singleton.mp hk
    rw [eq] at good
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_singleton_self _,val.symm.trans good⟩
  · simp at length

private theorem pinsFromModel {f : CNF Nat} (thin : Binary f) {a : Nat → Bool} (model : f.eval a = true)
    {l r : Lit} (sl : a l.1 = l.2) (sr : a r.1 = r.2) :
    ProjectedPins.Shared.check (build f) [l,r] = true :=
  (check_model thin [l,r]).mpr ⟨a,model,fun _ ht =>
    (List.mem_pair.mp ht).elim (fun h => h.symm ▸ sl) (fun h => h.symm ▸ sr)⟩

private theorem certify {base tail : CNF Nat} {names : List Nat}
    (thinB : Binary base) (thinT : Binary tail) (cover : Interface base tail names)
    (ok : scan (build (base ++ tail)) (build (base ++ UnitProjection.units (build (base ++ tail)) names)) names = true)
    (a : Nat → Bool) (context : base.eval a = true) :
    (UnitProjection.units (build (base ++ tail)) names).eval a = true ↔ GuardedCoreProjection.Projects tail names a := by
  let strong := build (base ++ tail)
  let u := UnitProjection.units strong names
  let bPlus := base ++ u
  let weak := build bPlus
  have thinStrong := binary_append thinB thinT
  have thinWeak : Binary bPlus := binary_append thinB (fun _ hr => (units_width hr).trans (by decide))
  refine ⟨?_,fun yes => kernel_sound thinStrong (glue cover context yes)⟩
  intro hullModel
  have weakModel : bPlus.eval a = true := by rw [CNF.eval_append,Bool.and_eq_true]; exact ⟨context,hullModel⟩
  have liveWeak : weak.1 = false := Bool.eq_false_iff.mpr
    (fun h => (GuardImplicationTable.conflict_exact thinWeak).mp h ⟨a,weakModel⟩)
  change scan strong weak names = true at ok
  obtain ⟨liveStrong,pairs⟩ : !strong.1 = true ∧ checkPairs strong weak names = true := by
    simpa [scan,liveWeak] using ok
  let pins := names.map (fun v => (v,a v))
  have read {l : Lit} (used : l ∈ pins) : l.1 ∈ names ∧ a l.1 = l.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨hv,rfl⟩
  have rows : ProjectedPins.Shared.check strong pins = true := by
    refine Bool.and_eq_true_iff.mpr ⟨liveStrong,List.all_eq_true.mpr ?_⟩
    intro l hl
    apply List.all_eq_true.mpr
    intro r hr
    have one := BinaryCoreSummary.mem_literals _ l |>.mpr (read hl).1
    have two := BinaryCoreSummary.mem_literals _ r |>.mpr (read hr).1
    have test := List.all_eq_true.mp (List.all_eq_true.mp pairs l one) r two
    have viable : ProjectedPins.Shared.check weak [l,r] = true :=
      pinsFromModel thinWeak weakModel (read hl).2 (read hr).2
    simpa [transfer,viable] using test
  obtain ⟨b,good,keep⟩ := (check_model thinStrong pins).mp rows
  rw [CNF.eval_append,Bool.and_eq_true] at good
  exact ⟨b,good.2,fun v hv => keep (v,a v) (List.mem_map_of_mem hv)⟩

private theorem complete_scan {base tail u : CNF Nat} {names : List Nat}
    (thinB : Binary base) (thinT : Binary tail) (cover : Interface base tail names)
    (narrow : ∀ r ∈ u,r.length ≤ 1) (within : ∀ r ∈ u,∀ l ∈ r,l.1 ∈ names)
    (equiv : ∀ a, base.eval a = true → (u.eval a = true ↔ GuardedCoreProjection.Projects tail names a)) :
    scan (build (base ++ tail)) (build (base ++ UnitProjection.units (build (base ++ tail)) names)) names = true := by
  let strong := build (base ++ tail)
  let kernel := UnitProjection.units strong names
  let bPlus := base ++ kernel
  let weak := build bPlus
  have strongWidth := binary_append thinB thinT
  have weakWidth : Binary bPlus := binary_append thinB (fun _ hr => (units_width hr).trans (by decide))
  have enough {a : Nat → Bool} (model : bPlus.eval a = true) :
      GuardedCoreProjection.Projects (base ++ tail) names a := by
    obtain ⟨bModel,kModel⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..) ▸ model)
    have unitModel : u.eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      kernel_entails_unit strongWidth (narrow r hr) (within r hr) (fun b strongOn => by
        rw [CNF.eval_append,Bool.and_eq_true] at strongOn
        have old := (equiv b strongOn.1).mpr ⟨b,strongOn.2,fun _ _ => rfl⟩
        exact (CNF.eval_eq_true_iff ..).mp old r hr) kModel)
    exact glue cover bModel ((equiv a bModel).mp unitModel)
  change scan strong weak names = true
  cases dead : weak.1 with
  | true => simp [scan,dead]
  | false =>
    have available : bPlus.Satisfiable := Classical.byContradiction fun no => by
      have h := (GuardImplicationTable.conflict_exact weakWidth).mpr no
      change weak.1 = true at h
      rw [dead] at h
      contradiction
    obtain ⟨a,wModel⟩ := available
    obtain ⟨b,both,_⟩ := enough wModel
    have openStrong : strong.1 = false := Bool.eq_false_iff.mpr (fun h =>
      (GuardImplicationTable.conflict_exact strongWidth).mp h ⟨b,both⟩)
    simp only [scan,dead,Bool.false_or,openStrong,Bool.not_false,Bool.true_and,checkPairs]
    apply List.all_eq_true.mpr
    intro l hl
    apply List.all_eq_true.mpr
    intro r hr
    by_cases hit : ProjectedPins.Shared.check weak [l,r] = true
    · obtain ⟨c,model,pins⟩ := (check_model weakWidth [l,r]).mp hit
      obtain ⟨d,conjoined,agrees⟩ := enough model
      have left := (BinaryCoreSummary.mem_literals _ _).mp hl
      have right := (BinaryCoreSummary.mem_literals _ _).mp hr
      have compatibility := compatible_from_model strongWidth conjoined
        ((agrees l.1 left).trans (pins l (by simp))) ((agrees r.1 right).trans (pins r (by simp)))
      change compatible strong l r = true at compatibility
      simp [transfer,hit,compatibility]
    · simp [transfer,Bool.eq_false_of_not_eq_true hit]

theorem run_exact {q : Query} {g : CNF Nat} (thinB : Binary q.1.1)
    (thinT : Binary q.1.2) (cover : Interface q.1.1 q.1.2 q.2) (hit : run q = some g) :
    (∀ r ∈ g, r.length ≤ 1 ∧ ∀ l ∈ r, l.1 ∈ q.2) ∧
      ∀ a, q.1.1.eval a = true → (g.eval a = true ↔ GuardedCoreProjection.Projects q.1.2 q.2 a) := by
  unfold run at hit
  dsimp only [allowed] at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact ⟨fun _ hr => ⟨units_width hr,units_scope hr⟩,certify thinB thinT cover (by assumption)⟩
  · contradiction

theorem run_iff_relative_units (q : Query) (thinB : Binary q.1.1) (thinT : Binary q.1.2)
    (cover : Interface q.1.1 q.1.2 q.2) :
    (∃ g,run q = some g) ↔
      ∃ u : CNF Nat, (∀ r ∈ u, r.length ≤ 1 ∧ ∀ l ∈ r, l.1 ∈ q.2) ∧
        ∀ a, q.1.1.eval a = true → (u.eval a = true ↔ GuardedCoreProjection.Projects q.1.2 q.2 a) := by
  constructor
  · rintro ⟨g,hit⟩
    exact ⟨g,run_exact thinB thinT cover hit⟩
  · rintro ⟨u,typed,equiv⟩
    have passes := complete_scan thinB thinT cover (fun r h => (typed r h).1)
      (fun r h => (typed r h).2) equiv
    exact ⟨UnitProjection.units (build (q.1.1 ++ q.1.2)) q.2,by simp [run,allowed,passes]⟩

theorem rejection_witness {q : Query} (thinB : Binary q.1.1) (thinT : Binary q.1.2)
    (cover : Interface q.1.1 q.1.2 q.2) (no : run q = none) :
    ∃ l r : Lit, l.1 ∈ q.2 ∧ r.1 ∈ q.2 ∧ ∃ a : Nat → Bool,
      q.1.1.eval a = true ∧ (allowed q).2.eval a = true ∧ a l.1 = l.2 ∧ a r.1 = r.2 ∧
        ¬ GuardedCoreProjection.Projects q.1.2 q.2 a := by
  let s := allowed q
  let bPlus := q.1.1 ++ s.2
  let weak := build bPlus
  have disabled : scan s.1 weak q.2 = false := by
    cases h : scan s.1 weak q.2
    · rfl
    · have : run q = some s.2 := by
        change (if scan s.1 weak q.2 then some s.2 else none) = some s.2
        simp [h]
      rw [no] at this
      contradiction
  have dead : weak.1 = false := by
    cases h : weak.1 <;> simp_all [scan]
  have thinWeak : Binary bPlus := binary_append thinB (fun _ hr => (units_width hr).trans (by decide))
  have alive : s.1.1 = false := by
    by_contra bad
    have clash : s.1.1 = true := Bool.eq_true_of_not_eq_false bad
    have empty : s.2 = [[]] := by
      change UnitProjection.units s.1 q.2 = [[]]
      simp [UnitProjection.units,clash]
    have unsat : ¬ bPlus.Satisfiable := by
      rintro ⟨a,model⟩
      change (q.1.1 ++ s.2).eval a = true at model
      simp [empty,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Clause.eval_nil] at model
    have conflict : weak.1 = true := (GuardImplicationTable.conflict_exact thinWeak).mpr unsat
    rw [dead] at conflict
    contradiction
  have missing : checkPairs s.1 weak q.2 = false := by simpa [scan,dead,alive] using disabled
  obtain ⟨l,seenL,miss⟩ := List.all_eq_false.mp missing
  have row : (BinaryCoreSummary.literals q.2).all (transfer s.1 weak l) = false := Bool.eq_false_iff.mpr miss
  obtain ⟨r,seenR,block⟩ := List.all_eq_false.mp row
  have viable : ProjectedPins.Shared.check weak [l,r] = true := by
    by_contra wrong
    exact block (by simp [transfer,Bool.eq_false_iff.mpr wrong])
  obtain ⟨a,model,pins⟩ := (check_model thinWeak [l,r]).mp viable
  have liveL := (BinaryCoreSummary.mem_literals _ _).mp seenL
  have liveR := (BinaryCoreSummary.mem_literals _ _).mp seenR
  have satL := pins l (by simp)
  have satR := pins r (by simp)
  change (q.1.1 ++ s.2).eval a = true at model
  rw [CNF.eval_append,Bool.and_eq_true] at model
  refine ⟨l,r,liveL,liveR,a,model.1,model.2,satL,satR,?_⟩
  intro extension
  obtain ⟨b,combined,agree⟩ := glue cover model.1 extension
  have same : compatible s.1 l r = true := compatible_from_model (binary_append thinB thinT) combined
    ((agree l.1 liveL).trans satL) ((agree r.1 liveR).trans satR)
  exact block (by simp [transfer,same])

#print axioms glue
#print axioms run_exact
#print axioms run_iff_relative_units
#print axioms rejection_witness

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeUnits
