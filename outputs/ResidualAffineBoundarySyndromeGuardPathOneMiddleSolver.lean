import ResidualAffineBoundarySyndromeGuardPathOneMiddleRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open Propagation (Feasible HasModel)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build conflict_exact)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (holds_agree)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Agree valid decoded decode_exact)

set_option maxHeartbeats 880000
set_option maxRecDepth 3900

def narrow (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def binaryPart (f : CNF Nat) : CNF Nat := f.filter narrow

def widePart (f : CNF Nat) : CNF Nat := f.filter fun r => !narrow r

theorem partition_exact (f : CNF Nat) (a : Assignment) :
    (binaryPart f).eval a = true ∧ (widePart f).eval a = true ↔ f.eval a = true := by
  simp only [CNF.eval_eq_true_iff,binaryPart,widePart,List.mem_filter]
  constructor
  · rintro ⟨one,two⟩ r hr
    cases h : narrow r with
    | true => exact one r ⟨hr,h⟩
    | false => exact two r ⟨hr,by simp [h]⟩
  · intro all
    exact ⟨fun r hr => all r hr.1,fun r hr => all r hr.1⟩

theorem binaryPart_width (f : CNF Nat) : ∀ r ∈ binaryPart f, r.length ≤ 2 := by
  intro r hr
  exact decide_eq_true_eq.mp (List.mem_filter.mp hr).2

def augment (wide : CNF Nat) (fs : Factors.Cuts) : Factors.Cuts :=
  fs.map (wide ++ ·)

def solveUnion (localCap wideCap : Nat) (o : Oracle) (wide : CNF Nat) (ws : List Wire) : Option Bool :=
  if o.1 then some false
  else (Factors.factor localCap ws).map fun fs => BypassPairs.solveCutList (wideCap+localCap) o (augment wide fs)

theorem solveUnion_exact {localCap wideCap : Nat} {base wide : CNF Nat} {ws : List Wire} {b : Bool}
    (binary : ∀ r ∈ base, r.length ≤ 2) (short : wide.length ≤ wideCap)
    (found : solveUnion localCap wideCap (build base) wide ws = some b) :
    b = true ↔ ∃ a : Assignment, base.eval a = true ∧ wide.eval a = true ∧ Feasible ws a := by
  unfold solveUnion at found
  split at found
  · rename_i inconsistent
    obtain rfl := Option.some.inj found
    refine ⟨by simp,fun ⟨a,yes,_⟩ => ?_⟩
    exact ((conflict_exact binary).mp inconsistent ⟨a,yes⟩).elim
  · cases h : Factors.factor localCap ws with
    | none => simp [h] at found
    | some fs =>
      have small : ∀ r ∈ augment wide fs, r.length ≤ wideCap+localCap := by
        intro r hr
        obtain ⟨g,atCut,rfl⟩ := List.mem_map.mp hr
        exact (List.length_append ..).le.trans (Nat.add_le_add short (Factors.factor_shape h g atCut))
      have answer : BypassPairs.solveCutList (wideCap+localCap) (build base) (augment wide fs) = b := by
        simpa only [h,Option.map_some,Option.some.injEq] using found
      rw [← answer,BypassPairs.solveCutList_exact binary small]
      constructor
      · rintro ⟨a,model,g,inside,current⟩
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inside
        rw [CNF.eval_append,Bool.and_eq_true] at current
        exact ⟨a,model,current.1,(Factors.factor_exact h a).mp ⟨r,hr,current.2⟩⟩
      · rintro ⟨a,model,wider,safe⟩
        obtain ⟨r,hr,yes⟩ := (Factors.factor_exact h a).mpr safe
        exact ⟨a,model,wide++r,List.mem_map_of_mem hr,by simp [CNF.eval_append,wider,yes]⟩

theorem solveUnion_total {localCap wideCap : Nat} {o : Oracle} {wide : CNF Nat} {ws : List Wire}
    (h : (Factors.factor localCap ws).isSome = true) :
    (solveUnion localCap wideCap o wide ws).isSome = true := by
  unfold solveUnion
  split
  · rfl
  · cases got : Factors.factor localCap ws with
    | none => simp [got] at h
    | some fs => rfl

def solveReduced (localCap wideCap : Nat) (F : Equations) (f : CNF Nat) (ws : List Wire) : Option Bool :=
  let wide := widePart f
  if wide.length ≤ wideCap then
    (AffineWidthTwo.replace F).bind fun G =>
      solveUnion localCap wideCap (build (binaryPart f ++ AffineWidthTwo.asCNF G)) wide ws
  else none

theorem solveReduced_exact {localCap wideCap : Nat} {F : Equations} {f : CNF Nat} {ws : List Wire} {b : Bool}
    (found : solveReduced localCap wideCap F f ws = some b) :
    b = true ↔ ∃ a : Assignment, F.Holds a ∧ f.eval a = true ∧ Feasible ws a := by
  simp only [solveReduced] at found
  split at found
  · rename_i short
    cases eq : AffineWidthTwo.replace F with
    | none => simp [eq] at found
    | some G =>
      rw [eq,Option.bind_some] at found
      obtain ⟨eqG,same⟩ := (AffineWidthTwo.replace_spec F G).mp eq
      have framed : AffineWidthTwo.Narrow G := eqG ▸ AffineWidthTwo.consequences_narrow F
      have binary : ∀ r ∈ binaryPart f ++ AffineWidthTwo.asCNF G, r.length ≤ 2 := by
        intro r hr
        exact (List.mem_append.mp hr).elim (binaryPart_width f r) (AffineWidthTwo.asCNF_width G r)
      rw [solveUnion_exact binary short found]
      apply exists_congr
      intro a
      rw [CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact framed,← same a,← partition_exact f a]
      tauto
  · contradiction

def solveGraph (localCap wideCap : Nat) (F : Equations) (ws : List Wire) : Option Bool :=
  let plan := strip ws
  solveReduced localCap wideCap F plan.1 plan.2

theorem solveGraph_exact {localCap wideCap : Nat} {F : Equations} {ws : List Wire} {b : Bool}
    (found : solveGraph localCap wideCap F ws = some b) : b = true ↔ HasModel F ws := by
  rw [solveReduced_exact found]
  exact exists_congr fun a => and_congr_right (fun _ => (strip_exact ws a).symm)

theorem solveGraph_total {localCap wideCap : Nat} {F G : Equations} {ws : List Wire}
    (narrowEnough : (widePart (strip ws).1).length ≤ wideCap) (frame : AffineWidthTwo.replace F = some G)
    (kept : (Factors.factor localCap (strip ws).2).isSome = true) :
    (solveGraph localCap wideCap F ws).isSome = true := by
  simp only [solveGraph,solveReduced,narrowEnough,ite_true,frame,Option.bind_some]
  exact solveUnion_total kept

def solveAt (localCap wideCap : Nat) (q : State) (extra : List Nat) : Option Bool :=
  let ns := visible q.1 extra
  if valid ns q.2 then solveGraph localCap wideCap q.1 (decoded ns q.2) else none

theorem solveAt_exact {localCap wideCap : Nat} {q : State} {extra : List Nat} {b : Bool}
    (found : solveAt localCap wideCap q extra = some b) : b = true ↔ Satisfiable q := by
  simp only [solveAt] at found
  split at found
  · rename_i approved
    rw [solveGraph_exact found]
    constructor
    · rintro ⟨a,frame,body⟩
      obtain ⟨v,agree,sat⟩ := (decode_exact approved a).mp body
      have preserved : q.1.Holds a ↔ q.1.Holds v := by
        apply holds_agree (ns := visible q.1 extra)
        · intro e he l hl
          exact List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hl⟩)
        · exact agree
      exact ⟨v,preserved.mp frame,sat⟩
    · rintro ⟨a,frame,sat⟩
      exact ⟨a,frame,(decode_exact approved a).mpr ⟨a,fun _ _ => rfl,sat⟩⟩
  · contradiction

end CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle
