import ResidualSemanticSupportChoiceMatching
import ResidualSemanticSupportChoiceLearning

/-! Apply the checked matching reduction to pinned choices before the earlier elimination. -/
namespace CanonicalResidual.SemanticSupport.PinnedMatching

open Cslib.Logic.PL ProjectionWidth
open BinaryAffine (Lit summary blocked binaryCore boundary)
open BoundaryStates (Fits)

def runWith (matcher : CNF Nat → CNF Nat → Option Bool)
    (table : CNF Nat) (pins : Clause Nat) (rows : CNF Nat) : Option Bool :=
  if blocked table pins then some true else
    let active := PinnedChoices.trim table pins rows
    match matcher table active with
    | some yes => some (!yes)
    | none => ChoiceHelly.run table active

def run := runWith ChoiceMatching.attempt

def SoundMatcher (matcher : CNF Nat → CNF Nat → Option Bool) : Prop :=
  ∀ {table rows b}, matcher table rows = some b →
    (b = true ↔ ChoicePair.Model (rows.zipIdx,ChoicePair.initialRelation table (ChoicePair.options rows.zipIdx)))

theorem runWith_exact {matcher : CNF Nat → CNF Nat → Option Bool} (sound : SoundMatcher matcher)
    {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows)
    (pinsScope : ∀ m ∈ pins, Unate.flip m ∈ names) {b : Bool}
    (hit : runWith matcher (summary base names) pins rows = some b) :
    b = true ↔ ¬ ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins ∧ rows.eval a = true := by
  let table := summary base names
  let active := PinnedChoices.trim table pins rows
  by_cases bad : blocked table pins = true
  · have old : PinnedChoices.run table pins rows = some b := by simpa [runWith,PinnedChoices.run,table,bad] using hit
    exact PinnedChoices.run_exact wide scope pinsScope old
  cases found : matcher table active with
  | none =>
    have old : PinnedChoices.run table pins rows = some b := by
      have q : ChoiceHelly.run table active = some b := by simpa [runWith,table,active,bad,found] using hit
      simpa [PinnedChoices.run,table,active,bad] using q
    exact PinnedChoices.run_exact wide scope pinsScope old
  | some yes =>
    have eq : b = !yes := by simpa [runWith,table,active,bad,found] using hit.symm
    obtain ⟨a,signal,fit⟩ := (ChoicePath.unblocked_iff wide pinsScope).mp (Bool.eq_false_iff.mpr bad)
    have unique : (active.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    have ready : ChoiceLeaf.Good table names (active.zipIdx.map Prod.fst) := by
      rw [List.zipIdx_map_fst]
      intro r hr l hl
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      obtain ⟨used,live⟩ := List.mem_filter.mp hl
      have name := scope s hs l used
      obtain ⟨w,core,bindings⟩ := (PinnedChoices.live_iff wide name pinsScope).mp live
      exact ⟨name,(ChoiceLeaf.feasible_iff wide name).mpr ⟨w,core,fun m hm => bindings m (by
        obtain rfl := List.mem_singleton.mp hm
        exact List.mem_cons_self)⟩⟩
    have restored : ChoiceLeaf.Models base (active.zipIdx.map Prod.fst) ↔
        ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins ∧ rows.eval a = true := by
      rw [List.zipIdx_map_fst]
      exact PinnedChoices.trim_exact wide scope pinsScope ⟨a,signal,fit⟩
    have answer := (sound found).trans
      ((ChoicePair.initialized_exact wide ⟨a,signal⟩ unique ready).trans restored)
    rw [eq,Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr answer

theorem run_exact {base : CNF Nat} (wide : ∀ r ∈ base, r.length ≤ 2)
    {names pins : List Lit} {rows : CNF Nat} (scope : ChoiceLeaf.Scoped names rows)
    (pinsScope : ∀ m ∈ pins, Unate.flip m ∈ names) {b : Bool}
    (hit : run (summary base names) pins rows = some b) :
    b = true ↔ ¬ ∃ a : Nat → Bool, base.eval a = true ∧ Fits a pins ∧ rows.eval a = true :=
  runWith_exact (@ChoiceMatching.attempt_exact) wide scope pinsScope hit

def probeWith (matcher : CNF Nat → CNF Nat → Option Bool) (f : CNF Nat) (pins : Clause Nat) : Option Bool :=
  let ctx := ChoiceLearning.context f
  runWith matcher ctx.1 pins ctx.2

def probe := probeWith ChoiceMatching.attempt

theorem probeWith_exact {matcher : CNF Nat → CNF Nat → Option Bool} (sound : SoundMatcher matcher)
    {f : CNF Nat} {pins : Clause Nat} (pinsScope : ∀ l ∈ pins, Unate.flip l ∈ boundary f)
    {b : Bool} (hit : probeWith matcher f pins = some b) : b = true ↔ ¬ ∃ a, f.eval a = true ∧ Fits a pins := by
  have scope : ChoiceLeaf.Scoped (boundary f) (ChoicePath.remaining f) := by
    intro r hr l hl
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩))
  apply (runWith_exact sound (BinaryAffine.binaryCore_width f) scope pinsScope hit).trans
  apply not_congr
  constructor
  · rintro ⟨a,base,pinned,pending⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,pinned⟩
    intro r hr
    by_cases small : r.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,decide_eq_true small⟩)
    · exact (CNF.eval_eq_true_iff ..).mp pending r
        (List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.lt_of_not_ge small)⟩)
  · rintro ⟨a,valid,pinned⟩
    have rows := (CNF.eval_eq_true_iff ..).mp valid
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => rows r (List.mem_filter.mp hr).1),pinned,
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => rows r (List.mem_filter.mp hr).1)⟩

theorem probe_exact {f : CNF Nat} {pins : Clause Nat} (pinsScope : ∀ l ∈ pins, Unate.flip l ∈ boundary f)
    {b : Bool} (hit : probe f pins = some b) : b = true ↔ ¬ ∃ a, f.eval a = true ∧ Fits a pins :=
  probeWith_exact (@ChoiceMatching.attempt_exact) pinsScope hit

def solveWith (matcher : CNF Nat → CNF Nat → Option Bool) (k : Nat) (f : CNF Nat) : Option Bool :=
  (probeWith matcher (ChoiceLearning.saturate k f) []).map (! ·)

def solve := solveWith ChoiceMatching.attempt

theorem solveWith_sound {matcher : CNF Nat → CNF Nat → Option Bool} (sound : SoundMatcher matcher)
    {k : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith matcher k f = some b) :
    b = true ↔ f.Satisfiable := by
  let g := ChoiceLearning.saturate k f
  change (probeWith matcher g []).map (! ·) = some b at hit
  cases checked : probeWith matcher g [] with
  | none => simp [checked] at hit
  | some bad =>
    have exactSat : bad = true ↔ ¬ g.Satisfiable := by
      simpa [CNF.Satisfiable,Fits] using (probeWith_exact sound (by simp) checked)
    have eq : b = !bad := by simpa [checked] using hit.symm
    rw [eq,Bool.not_eq_true',Bool.eq_false_iff]
    exact (not_congr exactSat).trans (not_not.trans (ChoiceLearning.saturate_sat k f))

theorem solve_sound {k : Nat} {f : CNF Nat} {b : Bool} (hit : solve k f = some b) :
    b = true ↔ f.Satisfiable := solveWith_sound (@ChoiceMatching.attempt_exact) hit

end CanonicalResidual.SemanticSupport.PinnedMatching
