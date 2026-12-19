import ResidualAffineBoundarySyndromeGuardPathBypassPairs
import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsOracle
import ResidualAffineBinaryAbsorptionNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open Propagation (Feasible HasModel)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build conflict_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain (Fits)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK pinOK_exact)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (holds_agree)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Agree valid decoded decode_exact)

set_option maxHeartbeats 820000
set_option maxRecDepth 3700

def solveBlock : Nat → Oracle → Clause Nat → CNF Nat → Bool
  | 0, o, pins, f => if f.isEmpty then pinOK (o,pins) else false
  | cap+1, o, pins, f =>
    if f.isEmpty then pinOK (o,pins)
    else (f.headD []).any fun l => solveBlock cap o (l :: pins) f.tail

theorem solveBlock_exact {cap : Nat} {base f : CNF Nat} {pins : Clause Nat}
    (binary : ∀ r ∈ base, r.length ≤ 2) (small : f.length ≤ cap) :
    solveBlock cap (build base) pins f = true ↔
      ∃ a : Assignment, base.eval a = true ∧ Fits pins a ∧ f.eval a = true := by
  induction cap generalizing f pins with
  | zero =>
    have empty : f = [] := List.length_eq_zero_iff.mp (by omega)
    subst f
    simpa [solveBlock,CNF.eval_nil] using pinOK_exact binary pins
  | succ cap ih =>
    cases f with
    | nil => simpa [solveBlock,CNF.eval_nil] using pinOK_exact binary pins
    | cons r tail =>
      have left : tail.length ≤ cap := by simpa using small
      simp only [solveBlock,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,List.tail_cons,
        List.any_eq_true,ih left]
      constructor
      · rintro ⟨l,hl,a,baseModel,withPin,tailModel⟩
        have current := (Clause.eval_eq_true_iff ..).mpr
          ⟨l,hl,(Literal.eval_eq_true_iff a l).mp (withPin l List.mem_cons_self)⟩
        exact ⟨a,baseModel,fun k hk => withPin k (List.mem_cons_of_mem _ hk),
          by simp [CNF.eval_cons,current,tailModel]⟩
      · rintro ⟨a,baseModel,pinModel,formula⟩
        rw [CNF.eval_cons,Bool.and_eq_true] at formula
        obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp formula.1
        have on := (Literal.eval_eq_true_iff a l).mpr yes
        exact ⟨l,hl,a,baseModel,fun k hk => (List.mem_cons.mp hk).elim (fun eq => eq.symm ▸ on) (pinModel k),
          formula.2⟩

def solveCutList (cap : Nat) (o : Oracle) (fs : Factors.Cuts) : Bool :=
  fs.any (solveBlock cap o [])

theorem solveCutList_exact {cap : Nat} {base : CNF Nat} {fs : Factors.Cuts}
    (binary : ∀ r ∈ base, r.length ≤ 2) (small : ∀ r ∈ fs, r.length ≤ cap) :
    solveCutList cap (build base) fs = true ↔
      ∃ a : Assignment, base.eval a = true ∧ ∃ r ∈ fs, r.eval a = true := by
  simp only [solveCutList,List.any_eq_true]
  constructor
  · rintro ⟨r,hr,solved⟩
    obtain ⟨a,model,_,yes⟩ := (solveBlock_exact binary (small r hr)).mp solved
    exact ⟨a,model,r,hr,yes⟩
  · rintro ⟨a,model,r,hr,yes⟩
    exact ⟨r,hr,(solveBlock_exact binary (small r hr)).mpr ⟨a,model,by simp [Fits],yes⟩⟩

def solveOracle (cap : Nat) (o : Oracle) (ws : List Wire) : Option Bool :=
  if o.1 then some false else (Factors.factor cap ws).map (solveCutList cap o)

theorem solveOracle_exact {cap : Nat} {base : CNF Nat} {ws : List Wire} {b : Bool}
    (binary : ∀ r ∈ base, r.length ≤ 2) (found : solveOracle cap (build base) ws = some b) :
    b = true ↔ ∃ a : Assignment, base.eval a = true ∧ Feasible ws a := by
  unfold solveOracle at found
  split at found
  · rename_i inconsistent
    obtain rfl := Option.some.inj found
    refine ⟨by simp,fun ⟨a,yes,_⟩ => ?_⟩
    exact ((conflict_exact binary).mp inconsistent ⟨a,yes⟩).elim
  · cases h : Factors.factor cap ws with
    | none => simp [h] at found
    | some fs =>
      have answer : solveCutList cap (build base) fs = b := by simpa only [h,Option.map_some,Option.some.injEq] using found
      rw [← answer,solveCutList_exact binary (Factors.factor_shape h)]
      exact exists_congr fun a => and_congr_right (fun _ => Factors.factor_exact h a)

theorem solveOracle_total {cap : Nat} {o : Oracle} {ws : List Wire} (h : (Factors.factor cap ws).isSome = true) :
    (solveOracle cap o ws).isSome = true := by
  unfold solveOracle
  split
  · rfl
  · cases got : Factors.factor cap ws with
    | none => simp [got] at h
    | some fs => rfl

def solveReduced (cap : Nat) (F : Equations) (f : CNF Nat) (ws : List Wire) : Option Bool :=
  (AffineWidthTwo.replace F).bind fun G => solveOracle cap (build (f ++ AffineWidthTwo.asCNF G)) ws

theorem solveReduced_exact {cap : Nat} {F : Equations} {f : CNF Nat} {ws : List Wire} {b : Bool}
    (binary : ∀ r ∈ f, r.length ≤ 2) (found : solveReduced cap F f ws = some b) :
    b = true ↔ ∃ a : Assignment, F.Holds a ∧ f.eval a = true ∧ Feasible ws a := by
  unfold solveReduced at found
  cases eq : AffineWidthTwo.replace F with
  | none => simp [eq] at found
  | some G =>
    rw [eq,Option.bind_some] at found
    obtain ⟨eqG,same⟩ := (AffineWidthTwo.replace_spec F G).mp eq
    have narrow : AffineWidthTwo.Narrow G := eqG ▸ AffineWidthTwo.consequences_narrow F
    have fit : ∀ r ∈ f ++ AffineWidthTwo.asCNF G, r.length ≤ 2 := by
      intro r hr
      exact (List.mem_append.mp hr).elim (binary r) (AffineWidthTwo.asCNF_width G r)
    rw [solveOracle_exact fit found]
    apply exists_congr
    intro a
    rw [CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact narrow,← same a]
    tauto

def solveGraph (cap : Nat) (F : Equations) (ws : List Wire) : Option Bool :=
  let out := strip ws
  solveReduced cap F out.1 out.2

theorem solveGraph_exact {cap : Nat} {F : Equations} {ws : List Wire} {b : Bool}
    (found : solveGraph cap F ws = some b) : b = true ↔ HasModel F ws := by
  rw [solveReduced_exact (strip_width ws) found]
  exact exists_congr fun a => and_congr_right (fun _ => (strip_exact ws a).symm)

theorem solveGraph_total {cap : Nat} {F G : Equations} {ws : List Wire}
    (frame : AffineWidthTwo.replace F = some G) (kept : (Factors.factor cap (strip ws).2).isSome = true) :
    (solveGraph cap F ws).isSome = true := by
  simp only [solveGraph,solveReduced,frame,Option.bind_some]
  exact solveOracle_total kept

def solveAt (cap : Nat) (q : State) (extra : List Nat) : Option Bool :=
  let ns := visible q.1 extra
  if valid ns q.2 then solveGraph cap q.1 (decoded ns q.2) else none

theorem solveAt_exact {cap : Nat} {q : State} {extra : List Nat} {b : Bool}
    (found : solveAt cap q extra = some b) : b = true ↔ Satisfiable q := by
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

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs
