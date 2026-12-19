import ResidualUnitBankAnchorHorn
import ResidualProbeNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

/-! Split each incidence component only after unit propagation and a direct leaf test.
The two children may require different splits and different Horn orientations. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive

open Cslib.Logic.PL Cslib.Complexity
open Barrier (UnitShape Representable encBanks)
open PhaseJoin.Cofactor.HornBlock
open SemanticSupport
open BinaryTorsoPath.Mixed (orElse_sound orElse_later meet_exact_for meet_total_for)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces)

def narrow (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 2))

def Leaf (f : CNF Nat) : Prop :=
  (∀ r ∈ f,r.length ≤ 2) ∨ Orientation.Renamable f ∨ Orientation.Renamable (BinaryQuotient.prepare f)

def leaf (f : CNF Nat) : Option Bool :=
  if narrow f then some (TwoSAT.solve f) else hornEither f

theorem narrow_iff (f : CNF Nat) : narrow f = true ↔ ∀ r ∈ f,r.length ≤ 2 := by
  simp [narrow,List.all_eq_true]

theorem leaf_exact {f : CNF Nat} {b : Bool} (found : leaf f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases small : narrow f = true
  · have eq : TwoSAT.solve f = b := by simpa [leaf,small] using found
    rw [← eq,TwoSAT.solve_eq_true_iff,and_iff_right ((narrow_iff f).mp small)]
  · exact hornEither_exact (by simpa [leaf,small] using found : hornEither f = some b)

theorem leaf_covered (f : CNF Nat) : (leaf f).isSome = true ↔ Leaf f := by
  by_cases small : narrow f = true
  · simp only [leaf,small,ite_true,Option.isSome_some, true_iff]
    exact Or.inl ((narrow_iff f).mp small)
  · have no := (narrow_iff f).not.mp small
    simp [leaf,Leaf,small,no,hornEither_total]

def join (p : Option Bool × Option Bool) : Option Bool :=
  p.1.bind fun b => p.2.map fun c => b || c

private theorem join_some {a c : Option Bool} {b : Bool} :
    join (a,c) = some b ↔ ∃ l r,a = some l ∧ c = some r ∧ (l || r) = b := by
  cases a <;> cases c <;> simp [join]

def check : Nat → CNF Nat → Option Bool
  | 0, f => leaf f.unitPropagate
  | d+1, f =>
    let g := f.unitPropagate
    (leaf g).orElse fun _ => g.distinctVars.findSome? fun v =>
      join (check d (g.restrict v false),check d (g.restrict v true))

/-- The variable can be chosen separately at every node of the decision tree. -/
def Covered : Nat → CNF Nat → Prop
  | 0, f => Leaf f.unitPropagate
  | d+1, f =>
    let g := f.unitPropagate
    Leaf g ∨ ∃ v ∈ g.distinctVars,
      Covered d (g.restrict v false) ∧ Covered d (g.restrict v true)

theorem check_exact {d : Nat} {f : CNF Nat} {b : Bool} (found : check d f = some b) :
    b = true ↔ f.Satisfiable := by
  induction d generalizing f b with
  | zero => exact (leaf_exact found).trans (CNF.satisfiable_unitPropagate_iff _)
  | succ d ih =>
    let g := f.unitPropagate
    refine (orElse_sound (fun _ => leaf_exact) ?_ found).trans (CNF.satisfiable_unitPropagate_iff f)
    intro out picked
    obtain ⟨_,v,_,_,both,_⟩ := List.findSome?_eq_some_iff.mp picked
    obtain ⟨l,r,left,right,rfl⟩ := join_some.mp both
    rw [Bool.or_eq_true,ih left,ih right,← CNF.satisfiable_iff_restrict]

private theorem lookup_some {A B : Type} (xs : List A) (offer : A → Option B) :
    (xs.findSome? offer).isSome = true ↔ ∃ a ∈ xs,(offer a).isSome = true := by
  constructor
  · cases h : xs.findSome? offer with
    | none => simp
    | some b =>
      obtain ⟨pre,a,post,eq,here,_⟩ := List.findSome?_eq_some_iff.mp h
      exact fun _ => ⟨a,by simp [eq],by simp [here]⟩
  · rintro ⟨a,used,hit⟩
    cases h : xs.findSome? offer with
    | some b => rfl
    | none => simp [(List.findSome?_eq_none_iff.mp h) a used] at hit

theorem check_covered (d : Nat) (f : CNF Nat) : (check d f).isSome = true ↔ Covered d f := by
  induction d generalizing f with
  | zero => exact leaf_covered _
  | succ d ih =>
    have merge (a b : Option Bool) : (join (a,b)).isSome = true ↔
        (a.isSome = true ∧ b.isSome = true) := by cases a <;> cases b <;> simp [join]
    rw [check,Covered]
    cases h : leaf f.unitPropagate with
    | none =>
      have no : ¬ Leaf f.unitPropagate := fun leaf => by
        have yes := (leaf_covered _).mpr leaf
        simp [h] at yes
      simp only [Option.orElse_none,no,false_or,lookup_some,merge,ih]
    | some b =>
      have yes : Leaf f.unitPropagate := (leaf_covered _).mp (by simp [h])
      simp [yes]

theorem covered_mono {d : Nat} {f : CNF Nat} (ready : Covered d f) : Covered (d+1) f := by
  induction d generalizing f with
  | zero => exact Or.inl ready
  | succ d ih =>
    rcases ready with terminal | ⟨v,used,left,right⟩
    · exact Or.inl terminal
    · exact Or.inr ⟨v,used,ih left,ih right⟩

def localAnswers (d : Nat) (f : CNF Nat) : List (Option Bool) :=
  (pieces f).map fun p => check d p.2

def components (d : Nat) (f : CNF Nat) : Option Bool :=
  if Probe.emptyRow f then some false else meet (localAnswers d f)

theorem components_exact {d : Nat} {f : CNF Nat} {b : Bool} (found : components d f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases bad : Probe.emptyRow f = true
  · have eq : false = b := by simpa [components,bad] using found
    subst b
    refine ⟨fun impossible => Bool.noConfusion impossible,fun ⟨a,yes⟩ => ?_⟩
    have impossible := (CNF.eval_eq_true_iff ..).mp yes [] (Probe.emptyRow_iff f |>.mp bad)
    simp at impossible
  · have fresh : [] ∉ f := fun hit => bad ((Probe.emptyRow_iff f).mpr hit)
    exact meet_exact_for (check d) check_exact fresh (by simpa [components,bad,localAnswers] using found)

theorem components_total {d : Nat} {f : CNF Nat} (ready : ∀ p ∈ pieces f,Covered d p.2) :
    ∃ b,components d f = some b := by
  by_cases bad : Probe.emptyRow f = true
  · exact ⟨false,by simp [components,bad]⟩
  · have each p hp := (check_covered d _).mpr (ready p hp)
    obtain ⟨b,out⟩ := meet_total_for (check d) (f := f) (fun p hp => by
      have yes := each p hp
      cases h : check d p.2 with
      | none => simp [h] at yes
      | some c => exact ⟨c,rfl⟩)
    exact ⟨b,by simpa [components,bad,localAnswers] using out⟩

def whole (d : Nat) (f : CNF Nat) : Option Bool :=
  (leaf f).orElse fun _ => components d f.unitPropagate

theorem whole_exact {d : Nat} {f : CNF Nat} {b : Bool} (found : whole d f = some b) :
    b = true ↔ f.Satisfiable :=
  orElse_sound (fun _ => leaf_exact)
    (fun _ hit => (components_exact hit).trans (CNF.satisfiable_unitPropagate_iff _)) found

theorem whole_total {d : Nat} {f : CNF Nat}
    (ready : ∀ p ∈ pieces f.unitPropagate,Covered d p.2) : ∃ b,whole d f = some b :=
  orElse_later (components_total ready)

theorem whole_retains {d : Nat} {f : CNF Nat} {b : Bool} (old : hornEither f = some b) :
    whole d f = some b := by
  by_cases small : narrow f = true
  · have raw : leaf f = some (TwoSAT.solve f) := by simp [leaf,small]
    have same : TwoSAT.solve f = b := Bool.eq_iff_iff.mpr ((leaf_exact raw).trans (hornEither_exact old).symm)
    simp [whole,raw,same]
  · simp [whole,leaf,small,old]

def solve (d : Nat) (fs : Banks) : Option Bool :=
  if fits fs then (whole d (fastObstruction fs)).map (fun b => !b) else none

theorem solve_exact {d : Nat} {fs : Banks} {b : Bool} (found : solve d fs = some b) :
    UnitShape fs ∧ (b = true ↔ Representable fs) := by
  unfold solve at found
  split at found
  · rename_i ready
    have shape := (fits_iff fs).mp ready
    obtain ⟨value,answer,rfl⟩ := Option.map_eq_some_iff.mp found
    have after : (fastObstruction fs).Satisfiable ↔ (Barrier.obstruction fs).Satisfiable :=
      exists_congr (fun a => by rw [fastObstruction_eval shape a])
    have wide : ∀ g ∈ fs,∀ r ∈ g,r.length ≤ 2 := fun g hg r hr => by rw [(shape g hg).2.1 r hr]; decide
    have decideFor := (whole_exact answer).trans (after.trans ((Barrier.obstruction_exact shape).trans
      (not_congr (Barrier.reverse_iff_representable wide))))
    have flip : (!value = true) ↔ ¬ (value = true) := by cases value <;> simp
    exact ⟨shape,flip.trans ((not_congr decideFor).trans not_not)⟩
  · simp at found

theorem solve_retains {d : Nat} {fs : Banks} {b : Bool} (old : UnitAnchor.solve fs = some b) :
    solve d fs = some b := by
  by_cases ready : fits fs = true
  · have got : Option.map (fun b => !b) (hornEither (fastObstruction fs)) = some b := by
      simpa [UnitAnchor.solve,ready] using old
    obtain ⟨a,hit,rfl⟩ := Option.map_eq_some_iff.mp got
    simp [solve,ready,whole_retains hit]
  · simp [UnitAnchor.solve,ready] at old

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive
