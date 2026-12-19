import ResidualRelativeBinaryClosurePackets
import ResidualAffineLocalBinaryInterfaceNative

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open AffineConditionedPackets (System Source)
open GuardedCoreProjection (Projects)
open GuardComponents (Block Query)
open PrivatePivotBinaryInterface (raw blocks inside_kept)
open BinaryComponentInterface (inside)
open TwoNameComponentQuotient (Names)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffinePairPackets (Models)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF boundary_exact boundary_scope boundary_width)

set_option maxHeartbeats 2300000
set_option maxRecDepth 17000

def entails (g : CNF Nat) (c : Clause Nat) : Bool :=
  !TwoSAT.solve (AffineCertificate.assumptions c ++ g)

private theorem assumptions_exact (c : Clause Nat) (a : Assignment) :
    (AffineCertificate.assumptions c).eval a = true ↔ c.eval a = false := by
  constructor
  · intro pins
    apply Bool.eq_false_of_not_eq_true
    rintro yes
    obtain ⟨l,hl,atL⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have kept := (CNF.eval_eq_true_iff ..).mp pins _ (List.mem_map_of_mem (f := fun l : Literal Nat => [(l.1,!l.2)]) hl)
    have wrong : a l.1 = !l.2 := by simpa [Clause.eval_cons,Literal.eval_eq_true_iff] using kept
    cases signed : l.2 <;> simp_all
  · exact AffineCertificate.assumptions_false

theorem entails_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (c : Clause Nat) :
    entails g c = true ↔ ∀ a : Assignment,g.eval a = true → c.eval a = true := by
  have width : ∀ r ∈ AffineCertificate.assumptions c ++ g,r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with pins | uses
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pins
      simp
    · exact thin r uses
  have no : entails g c = true ↔ ¬ (AffineCertificate.assumptions c ++ g).Satisfiable := by
    rw [entails,Bool.not_eq_true',Bool.eq_false_iff]
    apply not_congr
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
  rw [no]
  simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,assumptions_exact]
  constructor
  · intro contradiction_ a good
    apply Bool.eq_true_of_not_eq_false
    exact fun bad => contradiction_ ⟨a,bad,good⟩
  · rintro law ⟨a,off,model⟩
    exact Bool.noConfusion (off.symm.trans (law a model))

def check (f g : CNF Nat) : Bool := f.all (entails g)

theorem check_exact {f g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) :
    check f g = true ↔ ∀ a : Assignment,g.eval a = true → f.eval a = true := by
  simp only [check,List.all_eq_true,entails_exact thin]
  exact ⟨fun law a full => (CNF.eval_eq_true_iff ..).mpr (fun r hr => law r hr a full),
    fun law r hr a good => (CNF.eval_eq_true_iff ..).mp (law a good) r hr⟩

def certify (s : Source) : Option (CNF Nat) :=
  let g := RelativeBinaryClosurePackets.close s
  if check s.2 g then some g else none

theorem certify_width {s : Source} {g : CNF Nat} (hit : certify s = some g) :
    ∀ r ∈ g,r.length ≤ 2 := by
  simp only [certify] at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    exact RelativeBinaryClosurePackets.close_width s
  · contradiction

theorem certify_exact {s : Source} {g : CNF Nat} (hit : certify s = some g)
    (board : ∀ a : Assignment,s.2.eval a = true → s.1.Holds a) (a : Assignment) :
    g.eval a = true ↔ s.2.eval a = true := by
  simp only [certify] at hit
  split at hit
  · rename_i test
    obtain rfl := (Option.some.inj hit).symm
    exact ⟨(check_exact (RelativeBinaryClosurePackets.close_width s)).mp test a,
      fun model => RelativeBinaryClosurePackets.rounds_sound (board a model) model _⟩
  · contradiction

theorem certify_recognizes (s : Source)
    (sound : ∀ a : Assignment,s.2.eval a = true → s.1.Holds a) :
    (certify s).isSome = true ↔ ∀ a : Assignment,
      (RelativeBinaryClosurePackets.close s).eval a = true ↔ s.2.eval a = true := by
  constructor
  · intro yes
    obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp yes
    intro a
    simp only [certify] at hit
    split at hit
    · rename_i test
      exact ⟨(check_exact (RelativeBinaryClosurePackets.close_width s)).mp test a,
        fun model => RelativeBinaryClosurePackets.rounds_sound (sound a model) model _⟩
    · contradiction
  · intro exact_
    have test := (check_exact (RelativeBinaryClosurePackets.close_width s)).mpr
      (fun a => (exact_ a).mp)
    simp [certify,test]

theorem certify_of_presentation {s : Source} {h : CNF Nat}
    (compiled : ∀ r ∈ h,r ∈ RelativeBinaryClosurePackets.pool s ∧ RelativeBinaryClosurePackets.Derivable s r)
    (law : ∀ a : Assignment,h.eval a = true → s.2.eval a = true) :
    (certify s).isSome = true := by
  have test := (check_exact (RelativeBinaryClosurePackets.close_width s)).mpr (fun a model => by
    apply law a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    exact (CNF.eval_eq_true_iff ..).mp model r
      ((RelativeBinaryClosurePackets.closure_characterized s r).mpr (compiled r used)))
  simp [certify,test]

def binary (b : Block) : Option (CNF Nat) :=
  (certify (AffineCoordinatePackets.board (raw b),raw b)).map (fun f => boundaryCNF f (inside b))

theorem binary_exact {b : Block} {g : CNF Nat} (hit : binary b = some g) (a : Assignment) :
    g.eval a = true ↔ Projects (raw b) (inside b) a := by
  obtain ⟨f,compiled,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [boundary_exact (certify_width compiled)]
  exact exists_congr (fun w => (certify_exact compiled
    (fun _ => AffineCoordinatePackets.board_sound) w).and Iff.rfl)

theorem binary_width {b : Block} {g : CNF Nat} (hit : binary b = some g) :
    ∀ r ∈ g,r.length ≤ 2 := by
  obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact boundary_width f (inside b)

theorem binary_scope {b : Block} {g : CNF Nat} (hit : binary b = some g) :
    g.vars ⊆ inside b := by
  obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  intro v hv
  obtain ⟨r,hr,s,used⟩ := CNF.mem_vars.mp hv
  exact boundary_scope f (inside b) hr used

theorem projected_majority {b : Block} {g : CNF Nat} (found : binary b = some g)
    {a c d : Assignment} (first : Projects (raw b) (inside b) a)
    (second : Projects (raw b) (inside b) c) (third : Projects (raw b) (inside b) d) :
    Projects (raw b) (inside b) (BinaryComponentInterface.majority a c d) :=
  (binary_exact found _).mp (BinaryComponentInterface.binary_cnf_majority (binary_width found)
    ((binary_exact found _).mpr first) ((binary_exact found _).mpr second) ((binary_exact found _).mpr third))

def report (b : Block) : Option State :=
  ((binary b).map (fun f => (([],f) : State))).orElse (fun _ => RelativeBinaryClosurePackets.report b)

theorem report_exact {q : Query} {b : Block} {out : State} (used : b ∈ blocks q)
    (hit : report b = some out) :
    (∀ r ∈ out.2,r.length ≤ 2) ∧
    (∀ x,Models out x → ∃ a,GuardComponents.accepts b x a) ∧
    (∀ x a,GuardComponents.accepts b x a → Models out (blend q.2 x a)) := by
  cases h : binary b with
  | none => exact RelativeBinaryClosurePackets.report_exact used (by simpa [report,h] using hit)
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

theorem cut_binary_ready {q : Query} (all : ∀ b ∈ blocks q,∃ g,report b = some ([],g)) :
    (decideCut q).isSome = true := by
  have taken : ((blocks q).map report).all Option.isSome = true := by
    simp only [List.all_eq_true,List.forall_mem_map]
    intro b used
    obtain ⟨_,got⟩ := all b used
    simp [got]
  let ys := (blocks q).map fun b => (report b).getD ([],[])
  have empty : ys.flatMap Prod.fst = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro v hv
    obtain ⟨b,used,rfl⟩ := List.mem_map.mp hv
    obtain ⟨g,h⟩ := all b used
    simp [h]
  have got : prepare q = some ([],(ys.flatMap Prod.snd).dedup) := by
    simp only [prepare,AffinePairPackets.merge,taken,ite_true,List.map_map,Function.comp_def]
    change some ((ys.flatMap Prod.fst).dedup,(ys.flatMap Prod.snd).dedup) =
      some ([],(ys.flatMap Prod.snd).dedup)
    simp [empty]
  have width := (prepare_exact got).1
  have complete := AffinePairPackets.finish_small_presentation width (H := [])
    (by simp) (fun _ => Iff.rfl)
  simpa [decideCut,got] using complete

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (locate f).orElse (fun _ => RelativeBinaryClosurePackets.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact RelativeBinaryClosurePackets.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    obtain ⟨_,s,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : c = b := by simpa [solveWith,h] using hit
    exact eq ▸ cut_exact ans

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names} {b : Bool}
    (used : s ∈ CoveredPairClosure.candidates f) (got : decideCut (f,s) = some b) :
    solveWith cap f = some b := by
  cases h : locate f with
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) s used
    rw [got] at bad
    contradiction
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (cut_exact got).symm)
    simp [solveWith,h,same]

theorem extends_relative_binary {cap : Nat} {f : CNF Nat} {b : Bool}
    (got : RelativeBinaryClosurePackets.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate f with
  | none => simpa [solveWith,h] using got
  | some c =>
    obtain ⟨_,t,_,_,ans,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((cut_exact ans).trans (RelativeBinaryClosurePackets.solve_with_exact got).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets
