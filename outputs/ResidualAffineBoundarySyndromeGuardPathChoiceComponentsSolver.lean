import ResidualAffineBoundarySyndromeGuardPathChoiceComponentsRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open Propagation (Feasible HasModel)
open OneMiddle (binaryPart widePart partition_exact binaryPart_width strip_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build conflict_exact)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (holds_agree)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire valid decoded decode_exact)

set_option maxHeartbeats 1100000
set_option maxRecDepth 4100

def combine (xs : List (Option Bool)) : Option Bool :=
  if xs.contains (some true) then some true else if xs.contains none then none else some false

theorem combine_exact {xs : List (Option Bool)} {b : Bool} (found : combine xs = some b) :
    b = true ↔ some true ∈ xs := by
  unfold combine at found
  split at found
  · rename_i yes
    cases Option.some.inj found
    exact ⟨fun _ => List.contains_iff_mem.mp yes,fun _ => rfl⟩
  · rename_i no
    split at found
    · contradiction
    · cases Option.some.inj found
      exact ⟨by simp,fun h => (no (List.contains_iff_mem.mpr h)).elim⟩

theorem combine_known {xs : List (Option Bool)} {b : Bool} (found : combine xs = some b)
    (noneHere : none ∈ xs) : b = true := by
  unfold combine at found
  split at found
  · exact (Option.some.inj found).symm
  · rw [ite_eq_left (List.contains_iff_mem.mpr noneHere)] at found
    contradiction

def solveUnion (localCap cap : Nat) (o : Oracle) (wide : CNF Nat) (ws : List Wire) : Option Bool :=
  if o.1 then some false
  else (Factors.factor localCap ws).bind fun fs =>
    combine (fs.map fun g => run cap o (wide ++ g))

theorem solveUnion_exact {localCap cap : Nat} {base wide : CNF Nat} {ws : List Wire} {b : Bool}
    (binary : ∀ r ∈ base, r.length ≤ 2)
    (found : solveUnion localCap cap (build base) wide ws = some b) :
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
      rw [h,Option.bind_some] at found
      constructor
      · intro yes
        obtain ⟨g,hg,exactHit⟩ := List.mem_map.mp ((combine_exact found).mp yes)
        obtain ⟨a,model,passes⟩ := (run_exact binary exactHit).mp rfl
        rw [CNF.eval_append,Bool.and_eq_true] at passes
        exact ⟨a,model,passes.1,(Factors.factor_exact h a).mp ⟨g,hg,passes.2⟩⟩
      · rintro ⟨a,model,passed,safe⟩
        obtain ⟨g,hg,yes⟩ := (Factors.factor_exact h a).mpr safe
        cases localResult : run cap (build base) (wide ++ g) with
        | none => exact combine_known found (List.mem_map.mpr ⟨g,hg,localResult⟩)
        | some x =>
          have xYes : x = true := (run_exact binary localResult).mpr
            ⟨a,model,by simp [CNF.eval_append,passed,yes]⟩
          exact (combine_exact found).mpr (List.mem_map.mpr ⟨g,hg,xYes ▸ localResult⟩)

theorem solveUnion_total {localCap cap : Nat} {o : Oracle} {wide : CNF Nat}
    {ws : List Wire} {fs : Factors.Cuts} (cuts : Factors.factor localCap ws = some fs)
    (bounded : ∀ g ∈ fs, sizesOK cap (plan o (domains o (wide ++ g))) = true) :
    (solveUnion localCap cap o wide ws).isSome = true := by
  unfold solveUnion
  split
  · rfl
  · rw [cuts,Option.bind_some]
    unfold combine
    split
    · rfl
    · have complete : ¬ none ∈ fs.map (fun g => run cap o (wide ++ g)) := by
        intro lacks
        obtain ⟨g,hg,lacks⟩ := List.mem_map.mp lacks
        have := run_total (bounded g hg)
        simp [lacks] at this
      simp [complete]

def solveReduced (localCap cap : Nat) (F : Equations) (f : CNF Nat) (ws : List Wire) : Option Bool :=
  (AffineWidthTwo.replace F).bind fun G =>
    solveUnion localCap cap (build (binaryPart f ++ AffineWidthTwo.asCNF G)) (widePart f) ws

theorem solveReduced_exact {localCap cap : Nat} {F : Equations} {f : CNF Nat}
    {ws : List Wire} {b : Bool} (found : solveReduced localCap cap F f ws = some b) :
    b = true ↔ ∃ a : Assignment, F.Holds a ∧ f.eval a = true ∧ Feasible ws a := by
  unfold solveReduced at found
  cases eq : AffineWidthTwo.replace F with
  | none => simp [eq] at found
  | some G =>
    rw [eq,Option.bind_some] at found
    obtain ⟨eqG,same⟩ := (AffineWidthTwo.replace_spec F G).mp eq
    have framed : AffineWidthTwo.Narrow G := eqG ▸ AffineWidthTwo.consequences_narrow F
    have binary : ∀ r ∈ binaryPart f ++ AffineWidthTwo.asCNF G, r.length ≤ 2 := by
      intro r hr
      exact (List.mem_append.mp hr).elim (binaryPart_width f r) (AffineWidthTwo.asCNF_width G r)
    rw [solveUnion_exact binary found]
    apply exists_congr
    intro a
    rw [CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact framed,← same a,← partition_exact f a]
    tauto

def solveGraph (localCap cap : Nat) (F : Equations) (ws : List Wire) : Option Bool :=
  let route := OneMiddle.strip ws
  solveReduced localCap cap F route.1 route.2

theorem solveGraph_exact {localCap cap : Nat} {F : Equations} {ws : List Wire} {b : Bool}
    (found : solveGraph localCap cap F ws = some b) : b = true ↔ HasModel F ws := by
  rw [solveReduced_exact found]
  exact exists_congr fun a => and_congr_right (fun _ => (strip_exact ws a).symm)

theorem solveGraph_total {localCap cap : Nat} {F G : Equations} {ws : List Wire} {fs : Factors.Cuts}
    (affine : AffineWidthTwo.replace F = some G) (cuts : Factors.factor localCap (OneMiddle.strip ws).2 = some fs)
    (bounded : ∀ g ∈ fs, let f := (OneMiddle.strip ws).1
      let o := build (binaryPart f ++ AffineWidthTwo.asCNF G)
      let rows := widePart f ++ g
      sizesOK cap (plan o (domains o rows)) = true) :
    (solveGraph localCap cap F ws).isSome = true := by
  simp only [solveGraph,solveReduced,affine,Option.bind_some]
  exact solveUnion_total cuts bounded

def solveAt (localCap cap : Nat) (q : State) (extra : List Nat) : Option Bool :=
  let ns := visible q.1 extra
  if valid ns q.2 then solveGraph localCap cap q.1 (decoded ns q.2) else none

theorem solveAt_exact {localCap cap : Nat} {q : State} {extra : List Nat} {b : Bool}
    (found : solveAt localCap cap q extra = some b) : b = true ↔ Satisfiable q := by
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

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
