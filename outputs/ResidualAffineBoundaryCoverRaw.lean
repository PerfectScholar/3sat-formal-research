import ResidualAffineBoundaryCoverNative
import ResidualScopeGuardDistributedNative
import ResidualBinaryTorsoPairSearch

/-! Discover private guards before computing any boundary relation. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
open GuardedCoreProjection (Projects)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases (cofactor)

set_option maxHeartbeats 1300000

abbrev Input := CNF Nat × List Nat

def privatePair (ports : List Nat) (p : Ends) : Bool := !ports.contains p.1 && !ports.contains p.2

theorem privatePair_exact (ports : List Nat) (p : Ends) :
    privatePair ports p = true ↔ p.1 ∉ ports ∧ p.2 ∉ ports := by
  simp [privatePair]

def prepareSearch (q : Input) : Input := (PairSearch.ternary q.1,q.2)

def admissible (q : Input) (p : Ends) : Bool := privatePair q.2 p && PairSearch.valid (q.1,p)

def locateIn (q : Input) : Option Ends := (PairSearch.candidates q.1).find? (admissible q)

def locate (q : Input) : Option Ends := locateIn (prepareSearch q)

def PrivateCover (q : Input) (p : Ends) : Prop := p.1 ∉ q.2 ∧ p.2 ∉ q.2 ∧ PairSearch.Covers q.1 p

theorem locate_sound {q : Input} {p : Ends} (hit : locate q = some p) : PrivateCover q p := by
  have ok := Bool.and_eq_true_iff.mp (List.find?_some (p := admissible (prepareSearch q)) hit)
  have scope := (privatePair_exact q.2 p).mp ok.1
  have cover := (PairSearch.valid_iff (PairSearch.ternary q.1) p).mp ok.2
  exact ⟨scope.1,scope.2,fun r used wide => cover r (PairSearch.ternary_mem.mpr ⟨used,wide⟩)⟩

theorem candidate_private {ports : List Nat} {x y : Nat} (hx : x ∉ ports) (hy : y ∉ ports)
    {rows : CNF Nat} (all : ∀ r ∈ rows, Hits (x,y) r) :
    ∃ p ∈ PairSearch.extensions (rows,x), privatePair ports p = true ∧ PairSearch.valid (rows,p) = true := by
  cases h : PairSearch.missing (rows,x) with
  | none =>
    have kept (r : Clause Nat) (used : r ∈ rows) : PairSearch.uses x r = true := by
      have pass := (List.find?_eq_none.mp h) r used
      cases hh : PairSearch.uses x r <;> simp [hh] at pass ⊢
    refine ⟨(x,x),by simp [PairSearch.extensions,h],(privatePair_exact _ _).mpr ⟨hx,hx⟩,?_⟩
    exact List.all_eq_true.mpr fun r mem => by simp [PairSearch.hits,kept r mem]
  | some row =>
    have used := List.mem_of_find?_eq_some h
    have off := List.find?_some (p := fun r : Clause Nat => !PairSearch.uses x r) h
    obtain ⟨l,hl,pin | pin⟩ := all row used
    · have on := (PairSearch.uses_exact x row).mpr ⟨l,hl,pin⟩
      simp [on] at off
    · refine ⟨(x,y),?_,(privatePair_exact _ _).mpr ⟨hx,hy⟩,(PairSearch.valid_iff _ _).mpr all⟩
      rw [PairSearch.extensions,h]
      exact List.mem_map.mpr ⟨l,hl,by simp [pin]⟩

theorem locate_complete {q : Input} (nonempty : PairSearch.ternary q.1 ≠ []) (existsPair : ∃ p, PrivateCover q p) :
    (locate q).isSome = true := by
  obtain ⟨p,hu,hv,cover⟩ := existsPair
  have rowsCovered (r : Clause Nat) (used : r ∈ PairSearch.ternary q.1) : Hits p r :=
    cover r (PairSearch.ternary_mem.mp used).1 (PairSearch.ternary_mem.mp used).2
  obtain ⟨first,rs,rows⟩ := List.exists_cons_of_ne_nil nonempty
  rw [rows] at rowsCovered
  have orient (l : Literal Nat) (hl : l ∈ first) (y : Nat) (firstPrivate : l.1 ∉ q.2)
      (secondPrivate : y ∉ q.2) (all : ∀ r ∈ first :: rs, Hits (l.1,y) r) : (locate q).isSome = true := by
    obtain ⟨g,ext,scope,on⟩ := candidate_private firstPrivate secondPrivate all
    have mem : g ∈ PairSearch.candidates (first :: rs) :=
      List.mem_flatMap.mpr ⟨l,hl,ext⟩
    cases h : locate q with
    | some g => rfl
    | none =>
      have fail : (PairSearch.candidates (first :: rs)).find? (admissible (first :: rs,q.2)) = none := by
        simpa only [locate,locateIn,prepareSearch,rows] using h
      exact ((List.find?_eq_none.mp fail) g mem (Bool.and_eq_true_iff.mpr ⟨scope,on⟩)).elim
  obtain ⟨l,hl,has | has⟩ := rowsCovered first List.mem_cons_self
  · exact orient l hl p.2 (has ▸ hu) hv (by simpa only [has] using rowsCovered)
  · have reverse (r : Clause Nat) (used : r ∈ first :: rs) : Hits (p.2,p.1) r := by
      obtain ⟨k,hk,h⟩ := rowsCovered r used
      exact ⟨k,hk,h.symm⟩
    exact orient l hl p.1 (has ▸ hv) hu (by simpa only [has] using reverse)

def phase (f : CNF Nat) (p : Ends) (a b : Bool) : CNF Nat := (f.restrict p.1 a).restrict p.2 b

theorem phase_binary {q : Input} {p : Ends} (width : WidthThree q.1) (cover : PrivateCover q p) (a b : Bool) :
    LocalBinary.Binary (phase q.1 p a b) := by
  simpa only [LocalBinary.Binary,phase,cofactor,assign,Bool.not_not] using covering_cofactor_binary width cover.2.2 (a,b)

def projected (q : Input) (p : Ends) (a b : Bool) : CNF Nat :=
  Distributed.binaryProject (phase q.1 p a b,q.2)

def projectPair (q : Input) (p : Ends) : Four :=
  ((projected q p false false,projected q p false true),(projected q p true false,projected q p true true))

def projectBinary (q : Input) : Four := ((Distributed.binaryProject q,[[]]),([[]],[[]]))

theorem binaryProject_shape (q : Input) : (Distributed.binaryProject q).vars ⊆ q.2 ∧
    LocalBinary.Binary (Distributed.binaryProject q) := by
  refine ⟨?_,fun r mem => (Distributed.binaryProject_row mem).1⟩
  intro v mem
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp mem
  exact (Distributed.binaryProject_row hr).2 (v,b) lit

theorem projectPair_shape (q : Input) (p : Ends) : ScopedBinary q.2 (phases (projectPair q p)) := by
  intro f included
  simp only [phases,projectPair,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl <;> exact binaryProject_shape _

theorem projectBinary_shape (q : Input) : ScopedBinary q.2 (phases (projectBinary q)) := by
  intro f included
  simp only [phases,projectBinary,List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl | rfl | rfl
  · exact binaryProject_shape _
  all_goals simp [CNF.vars]

theorem projectBinary_exact {q : Input} (thin : LocalBinary.Binary q.1) (w : Assignment) :
    Members (phases (projectBinary q)) w ↔ Projects q.1 q.2 w := by
  have dead : CNF.eval w [[]] = false := rfl
  simpa [Members,phases,projectBinary,dead] using Distributed.binaryProject_exact thin w

theorem projectPair_exact {q : Input} {p : Ends} (width : WidthThree q.1) (cover : PrivateCover q p) (w : Assignment) :
    Members (phases (projectPair q p)) w ↔ Projects q.1 q.2 w := by
  constructor
  · rintro ⟨f,inPhase,on⟩
    have lift (a b : Bool) (good : (projected q p a b).eval w = true) : Projects q.1 q.2 w := by
      obtain ⟨z,model,agrees⟩ := (Distributed.binaryProject_exact (phase_binary width cover a b) w).mp good
      let out := Function.update (Function.update z p.2 b) p.1 a
      refine ⟨out,?_,?_⟩
      · simpa only [phase,CNF.eval_restrict] using model
      · intro v mem
        have hu : v ≠ p.1 := fun h => cover.1 (h ▸ mem)
        have hv : v ≠ p.2 := fun h => cover.2.1 (h ▸ mem)
        simpa only [out,Function.update_of_ne hu,Function.update_of_ne hv] using agrees v mem
    simp only [phases,projectPair,List.mem_cons,List.not_mem_nil,or_false] at inPhase
    rcases inPhase with rfl | rfl | rfl | rfl
    · exact lift false false on
    · exact lift false true on
    · exact lift true false on
    · exact lift true true on
  · rintro ⟨z,model,agrees⟩
    have inBranch : (phase q.1 p (z p.1) (z p.2)).eval z = true := by
      rw [phase,CNF.eval_restrict_of_eq rfl,CNF.eval_restrict_of_eq rfl]
      exact model
    have on := (Distributed.binaryProject_exact (q := (phase q.1 p (z p.1) (z p.2),q.2))
      (phase_binary width cover (z p.1) (z p.2)) w).mpr
      ⟨z,inBranch,agrees⟩
    have available (a b : Bool) : projected q p a b ∈ phases (projectPair q p) := by
      cases a <;> cases b <;> simp [phases,projectPair]
    exact ⟨projected q p (z p.1) (z p.2),available _ _,on⟩

def widthCheck (f : CNF Nat) (k : Nat) : Bool := f.all fun c => Decidable.decide (c.length ≤ k)

theorem widthCheck_exact (f : CNF Nat) (k : Nat) : widthCheck f k = true ↔ ∀ c ∈ f,c.length ≤ k := by
  simp [widthCheck,List.all_eq_true]

def cells (q : Input) : Option Four :=
  if widthCheck q.1 2 then some (projectBinary q) else
    if widthCheck q.1 3 then (locate q).map (projectPair q) else none

def Eligible (q : Input) : Prop := LocalBinary.Binary q.1 ∨ (WidthThree q.1 ∧ ∃ p,PrivateCover q p)

theorem cells_exact {q : Input} {t : Four} (hit : cells q = some t) :
    ScopedBinary q.2 (phases t) ∧ ∀ a, Members (phases t) a ↔ Projects q.1 q.2 a := by
  unfold cells at hit
  split at hit
  · rename_i thin
    obtain rfl := Option.some.inj hit
    exact ⟨projectBinary_shape q,projectBinary_exact ((widthCheck_exact ..).mp thin)⟩
  · split at hit
    · rename_i width
      cases h : locate q with
      | none => simp [h] at hit
      | some p =>
        have same : projectPair q p = t := by simpa [h] using hit
        rw [← same]
        exact ⟨projectPair_shape q p,projectPair_exact ((widthCheck_exact ..).mp width) (locate_sound h)⟩
    · contradiction

theorem cells_complete (q : Input) : (cells q).isSome = true ↔ Eligible q := by
  by_cases thin : widthCheck q.1 2 = true
  · exact ⟨fun _ => .inl ((widthCheck_exact ..).mp thin),fun _ => by simp [cells,thin]⟩
  have wideCondition : ¬ LocalBinary.Binary q.1 := (widthCheck_exact ..).not.mp thin
  by_cases width : widthCheck q.1 3 = true
  · have width3 := (widthCheck_exact ..).mp width
    have someThird : PairSearch.ternary q.1 ≠ [] := by
      intro null
      exact wideCondition fun r used => by
        have notThree : r.length ≠ 3 := fun exactly => by
          have mem := PairSearch.ternary_mem.mpr ⟨used,exactly⟩
          rw [null] at mem
          exact List.not_mem_nil mem
        have small := width3 r used
        omega
    constructor
    · intro hit
      cases h : locate q with
      | none => simp [cells,thin,width,h] at hit
      | some p => exact .inr ⟨width3,p,locate_sound h⟩
    · rintro (invalid | ⟨_,existsPair⟩)
      · exact (wideCondition invalid).elim
      · have found := locate_complete someThird existsPair
        cases h : locate q <;> simp [cells,thin,width,h] at found ⊢
  · have no : ¬ WidthThree q.1 := (widthCheck_exact ..).not.mp width
    simp [cells,thin,width,Eligible,wideCondition,no]

def summary (q : Input) : Option Equations := (cells q).bind fun t => check (t,q.2)

def ProjectedAffine (q : Input) (H : Equations) : Prop :=
  Support.Local q.2 H ∧ ∀ a, H.Holds a ↔ Projects q.1 q.2 a

theorem summary_exact {q : Input} {H : Equations} (hit : summary q = some H) : ProjectedAffine q H := by
  cases h : cells q with
  | none => simp [summary,h] at hit
  | some t =>
    obtain ⟨shape,exactPhase⟩ := cells_exact h
    have ok := check_exact shape (by simpa [summary,h] using hit)
    exact ⟨ok.1,fun a => (ok.2 a).trans (exactPhase a)⟩

theorem summary_complete (q : Input) : (summary q).isSome = true ↔ Eligible q ∧ ∃ H, ProjectedAffine q H := by
  cases h : cells q with
  | none =>
    have off : ¬ Eligible q := (cells_complete q).not.mp (by simp [h])
    simp [summary,h,off]
  | some t =>
    have ready := (cells_complete q).mp (by simp [h])
    obtain ⟨shape,exactPhase⟩ := cells_exact h
    simp only [summary,h,Option.bind_some,ready,true_and,check_complete (p := (t,q.2)) shape]
    exact exists_congr fun H => and_congr Iff.rfl (forall_congr' fun a => iff_congr Iff.rfl (exactPhase a))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw
