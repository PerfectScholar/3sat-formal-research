import ResidualBinaryExactClosurePackets

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryPivotClosurePackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardedCoreProjection (Projects)
open GuardComponents (Block Query)
open PrivatePivotBinaryInterface (raw blocks inside_kept)
open BinaryComponentInterface (inside)
open TwoNameComponentQuotient (Names)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffinePairPackets (Models)
open BoundedPivot (Input outsideRows phase)
open BinaryExactClosurePackets (entails entails_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF boundary_exact boundary_scope boundary_width)

set_option maxHeartbeats 300000
set_option maxRecDepth 20000

/-- Check the two phase lists directly, without emitting their distributed CNF. -/
def crossCheck (g first second : CNF Nat) : Bool :=
  first.all fun l => second.all fun r => entails g (l ++ r)

theorem cross_check_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (first second : CNF Nat) :
    crossCheck g first second = true ↔ ∀ a : Assignment,g.eval a = true →
      first.eval a = true ∨ second.eval a = true := by
  simp only [← PairProjection.disjoin_eval first second]
  rw [← BinaryExactClosurePackets.check_exact thin]
  simp only [BinaryExactClosurePackets.check,PairProjection.disjoin,
    CrossingProjection.resolve,List.all_flatMap,List.all_map,Function.comp_def,crossCheck]

def covers (p : Input) (g : CNF Nat) : Bool :=
  BinaryExactClosurePackets.check (outsideRows p) g && crossCheck g (phase p false) (phase p true)

theorem covers_exact {p : Input} {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) :
    covers p g = true ↔ ∀ a : Assignment,g.eval a = true →
      ∃ b : Bool,p.1.eval (Function.update a p.2 b) = true := by
  rw [covers,Bool.and_eq_true,BinaryExactClosurePackets.check_exact thin,cross_check_exact thin]
  have split (a : Assignment) : (∃ b : Bool,p.1.eval (Function.update a p.2 b) = true) ↔
      (outsideRows p).eval a = true ∧ ((phase p false).eval a = true ∨ (phase p true).eval a = true) := by
    rw [← BoundedPivot.output_exact p a,BoundedPivot.output,CNF.eval_append,Bool.and_eq_true,
      BoundedPivot.summary_eval,Bool.exists_bool]
    simp only [phase,CNF.eval_restrict]
  exact ⟨fun h a model => (split a).mpr ⟨h.1 a model,h.2 a model⟩,
    fun h => ⟨fun a model => ((split a).mp (h a model)).1,fun a model => ((split a).mp (h a model)).2⟩⟩

def survivors (p : Input) : Names := p.1.distinctVars.filter fun v => !(v == p.2)

def collect (f : CNF Nat) : CNF Nat :=
  RelativeBinaryClosurePackets.close (AffineCoordinatePackets.board f,f)

theorem collect_width (f : CNF Nat) : ∀ r ∈ collect f,r.length ≤ 2 :=
  RelativeBinaryClosurePackets.close_width _

theorem collect_sound {f : CNF Nat} {a : Assignment} (model : f.eval a = true) :
    (collect f).eval a = true :=
  RelativeBinaryClosurePackets.rounds_sound (AffineCoordinatePackets.board_sound model) model _

def candidate (p : Input) (g : CNF Nat) : CNF Nat := boundaryCNF g (survivors p)

def attempt (p : Input) (g : CNF Nat) : Option (CNF Nat) :=
  let summary := candidate p g
  if covers p summary then some summary else none

theorem attempt_width {p : Input} {g h : CNF Nat} (got : attempt p g = some h) :
    ∀ r ∈ h,r.length ≤ 2 := by
  simp only [attempt] at got
  split at got
  · obtain rfl := (Option.some.inj got).symm
    exact boundary_width g (survivors p)
  · contradiction

theorem attempt_exact {p : Input} {g h : CNF Nat}
    (thin : ∀ r ∈ g,r.length ≤ 2)
    (consequences : ∀ a : Assignment,p.1.eval a = true → g.eval a = true)
    (got : attempt p g = some h) (a : Assignment) :
    h.eval a = true ↔ ∃ bit : Bool,p.1.eval (Function.update a p.2 bit) = true := by
  simp only [attempt] at got
  split at got
  · rename_i test
    obtain rfl := (Option.some.inj got).symm
    refine ⟨(covers_exact (boundary_width g (survivors p))).mp test a,?_⟩
    rintro ⟨bit,valid⟩
    apply (boundary_exact thin (survivors p) a).mpr
    refine ⟨_,consequences _ valid,fun v used => Function.update_of_ne ?_ _ _⟩
    have off := (List.mem_filter.mp used).2
    intro same
    simp [same] at off
  · contradiction

theorem candidate_of_presentation {p : Input} {g h : CNF Nat}
    (thin : ∀ r ∈ g,r.length ≤ 2) (seen : h ⊆ g) (scope : h.vars ⊆ survivors p)
    (law : ∀ a : Assignment,h.eval a = true → ∃ bit : Bool,p.1.eval (Function.update a p.2 bit) = true) :
    (attempt p g).isSome = true := by
  have test : covers p (candidate p g) = true := (covers_exact (boundary_width g (survivors p))).mpr (by
    intro a good
    obtain ⟨w,model,agree⟩ := (boundary_exact thin (survivors p) a).mp good
    apply law a
    rw [← CNF.eval_congr (fun v hv => agree v (scope hv))]
    exact (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (seen used)))
  unfold attempt
  dsimp only
  rw [ite_eq_left test]
  rfl

def privateNames (f : CNF Nat) (ports : Names) : Names :=
  AffineCoordinatePackets.privateNames f ports

theorem private_off {f : CNF Nat} {ports : Names} {v : Nat} (used : v ∈ privateNames f ports) :
    v ∉ ports := by
  simpa using (List.mem_filter.mp used).2

def eliminate (f : CNF Nat) (ports : Names) : Option (CNF Nat) :=
  let bank := collect f
  (privateNames f ports).findSome? fun v => attempt (f,v) bank

theorem eliminate_of_available {f : CNF Nat} {ports : Names} {v : Nat}
    (used : v ∈ privateNames f ports) (good : (attempt (f,v) (collect f)).isSome = true) :
    (eliminate f ports).isSome = true := by
  cases h : eliminate f ports with
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) v used
    simp [bad] at good
  | some g => rfl

theorem eliminate_width {f : CNF Nat} {ports : Names} {g : CNF Nat}
    (got : eliminate f ports = some g) : ∀ r ∈ g,r.length ≤ 2 := by
  obtain ⟨_,v,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp got
  exact attempt_width hit

theorem eliminate_projects {f : CNF Nat} {ports : Names} {g : CNF Nat}
    (got : eliminate f ports = some g) (a : Assignment) :
    Projects g ports a ↔ Projects f ports a := by
  obtain ⟨left,v,right,cand,hit,_⟩ := List.findSome?_eq_some_iff.mp got
  have seen : v ∈ privateNames f ports := by rw [cand]; simp
  have exact_ := attempt_exact (p := (f,v)) (g := collect f) (collect_width f) (fun _ => collect_sound) hit
  constructor
  · rintro ⟨w,model,agree⟩
    obtain ⟨bit,yes⟩ := (exact_ w).mp model
    refine ⟨_,yes,fun t ht => ?_⟩
    have apart : t ≠ v := fun same => private_off seen (same ▸ ht)
    rw [Function.update_of_ne apart]
    exact agree t ht
  · rintro ⟨w,model,agree⟩
    exact ⟨w,(exact_ w).mpr ⟨w v,by simpa only [Function.update_eq_self] using model⟩,agree⟩

def binary (b : Block) : Option (CNF Nat) :=
  (eliminate (raw b) (inside b)).map (fun g => boundaryCNF g (inside b))

theorem binary_exact {b : Block} {g : CNF Nat} (hit : binary b = some g) (a : Assignment) :
    g.eval a = true ↔ Projects (raw b) (inside b) a := by
  obtain ⟨h,eliminated,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact (boundary_exact (eliminate_width eliminated) (inside b) a).trans (eliminate_projects eliminated a)

theorem binary_width {b : Block} {g : CNF Nat} (hit : binary b = some g) :
    ∀ r ∈ g,r.length ≤ 2 := by
  obtain ⟨h,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact boundary_width h (inside b)

def report (b : Block) : Option State :=
  ((binary b).map (fun g => (([],g) : State))).orElse (fun _ => BinaryExactClosurePackets.report b)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models out (blend q.2 x a)) := by
  cases h : binary b with
  | none => exact BinaryExactClosurePackets.report_exact used (by simpa [report,h] using hit)
  | some g =>
    have eq : ([],g) = out := by simpa [report,h] using hit
    subst out
    have exact_ (x : Assignment) := (binary_exact h x).trans (AffineConditionedPackets.raw_projection_exact used x)
    refine ⟨binary_width h,fun x good => (exact_ x).mp good.2,?_⟩
    intro x a onset
    refine ⟨by simp [AffineSystem.Holds],(exact_ _).mpr ⟨a,?_⟩⟩
    exact (BinaryComponentInterface.accepts_inside_congr
      (fun v hv => by simp [blend,inside_kept used hv])).mpr onset

def prepare (q : Query) : Option State := AffinePairPackets.merge ((blocks q).map report)

theorem prepare_exact {q : Query} {out : State} (hit : prepare q = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧ (Satisfiable out ↔ q.1.Satisfiable) :=
  AffinePairPackets.merge_exact hit (fun _ used _ => report_exact used)

def decideCut (q : Query) : Option Bool := (prepare q).bind AffinePairPackets.finish

theorem cut_exact {q : Query} {answer : Bool} (hit : decideCut q = some answer) :
    answer = true ↔ q.1.Satisfiable := by
  obtain ⟨out,built,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (AffinePairPackets.finish_exact decided).trans (prepare_exact built).2

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => BinaryExactClosurePackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact BinaryExactClosurePackets.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : c = b := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact ans

theorem extends_exact_binary {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : BinaryExactClosurePackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (BinaryExactClosurePackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.BinaryPivotClosurePackets
