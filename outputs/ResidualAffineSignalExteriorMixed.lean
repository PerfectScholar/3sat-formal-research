import ResidualAffineSignalExteriorAffineHull
import ResidualAffineRelativeBasisNative

/-! A rejected exterior profile can be separated by either a binary
clause or an affine equation. Each accepted profile satisfies every
chosen constraint. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary

open Cslib Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open TwoTerminal (Names outsideRows mem_local mem_outside)
open FreeProjection (Formula)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases accepts rowYes hull hull_shape hull_implies accepts_exact)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites prepare replies phase positives positives_iff phase_exact Extends)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (localState)

set_option maxRecDepth 6600
set_option maxHeartbeats 2500000

abbrev Choice := AffineEquation Nat ⊕ Clause Nat
abbrev SummaryInput := Names × Phases × Phases
abbrev MixedPacket := Names × State

def affineTest (p : Pins × AffineEquation Nat) : Bool :=
  ((p.2.vars.map (AffineHull.bit p.1)).sum == p.2.rhs)

theorem affineTest_exact (p : Pins) (e : AffineEquation Nat) :
    affineTest (p,e) = true ↔ e.Holds (AffineHull.bit p) := by
  simp [affineTest,AffineEquation.Holds]

def choose (p : State × Pins) : Option Choice :=
  match veto (p.1.2,p.2) with
  | some r => some (.inr r)
  | none => (p.1.1.find? fun e => !affineTest (p.2,e)).map Sum.inl

def candidates (q : Names × Phases) : State := (AffineHull.equations q,hull q.1 q.2)

def rejected (q : Phases × Phases) : Phases := q.1.filter fun p => !q.2.contains p

def chooseAll (q : SummaryInput) : List (Option Choice) :=
  let shared := candidates (q.1,q.2.2)
  (rejected q.2).map fun p => choose (shared,p)

def pickAffine : Option Choice → Option (AffineEquation Nat)
  | some (.inl e) => some e
  | _ => none

def pickClause : Option Choice → Option (Clause Nat)
  | some (.inr r) => some r
  | _ => none

def pack (xs : List (Option Choice)) : State := (xs.filterMap pickAffine,xs.filterMap pickClause)

def summarize (q : SummaryInput) : Option State :=
  let choices := chooseAll q
  if choices.all Option.isSome then some (pack choices) else none

def Admits (q : State) (p : Pins) : Prop := q.1.Holds (AffineHull.bit p) ∧ accepts q.2 p = true

def Scoped (q : State) (names : Names) : Prop :=
  (∀ e ∈ q.1,e.vars ⊆ names) ∧ ∀ r ∈ q.2,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ names

private theorem choose_affine {q : State} {p : Pins} {e : AffineEquation Nat}
    (hit : choose (q,p) = some (.inl e)) : e ∈ q.1 ∧ ¬ e.Holds (AffineHull.bit p) := by
  unfold choose at hit
  cases h : veto (q.2,p) with
  | some r => simp [h] at hit
  | none =>
    rw [h] at hit
    obtain ⟨x,found,same⟩ := Option.map_eq_some_iff.mp hit
    have eq : x = e := Sum.inl.inj same
    subst e
    have bad := List.find?_some (p := fun e => !affineTest (p,e)) found
    exact ⟨List.mem_of_find?_eq_some found,fun yes => by
      simp [(affineTest_exact p x).mpr yes] at bad⟩

private theorem choose_clause {q : State} {p : Pins} {r : Clause Nat}
    (hit : choose (q,p) = some (.inr r)) : r ∈ q.2 ∧ rowYes p r = false := by
  unfold choose at hit
  cases h : veto (q.2,p) with
  | none =>
    rw [h] at hit
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit
    contradiction
  | some row =>
    rw [h] at hit
    have same : row = r := Sum.inr.inj (Option.some.inj hit)
    subst row
    have bad := List.find?_some (p := fun r => !rowYes p r) h
    exact ⟨List.mem_of_find?_eq_some h,by simpa using bad⟩

private theorem no_choice {q : State} {p : Pins} (missing : choose (q,p) = none) : Admits q p := by
  unfold choose at missing
  cases h : veto (q.2,p) with
  | some row => simp [h] at missing
  | none =>
    rw [h] at missing
    have allAffine : q.1.find? (fun e => !affineTest (p,e)) = none := by
      cases h' : q.1.find? (fun e => !affineTest (p,e))
      · rfl
      · change (q.1.find? fun e => !affineTest (p,e)).map Sum.inl = none at missing
        simp [h'] at missing
    refine ⟨fun e used => (affineTest_exact p e).mp ?_,List.all_eq_true.mpr fun r hr => ?_⟩
    · have nothing := List.find?_eq_none.mp allAffine e used
      cases b : affineTest (p,e)
      · simp [b] at nothing
      · rfl
    · have nothing := List.find?_eq_none.mp h r hr
      cases b : rowYes p r
      · simp [b] at nothing
      · rfl

private theorem mem_affine_pack {xs : List (Option Choice)} {e : AffineEquation Nat} :
    e ∈ (pack xs).1 ↔ some (.inl e) ∈ xs := by
  rw [pack,List.mem_filterMap]
  constructor
  · rintro ⟨o,used,eq⟩
    rcases o with _ | (a | r) <;> simp [pickAffine] at eq
    subst a
    exact used
  · exact fun used => ⟨_,used,rfl⟩

private theorem mem_clause_pack {xs : List (Option Choice)} {r : Clause Nat} :
    r ∈ (pack xs).2 ↔ some (.inr r) ∈ xs := by
  rw [pack,List.mem_filterMap]
  constructor
  · rintro ⟨o,used,eq⟩
    rcases o with _ | (a | c) <;> simp [pickClause] at eq
    subst c
    exact used
  · exact fun used => ⟨_,used,rfl⟩

private theorem pack_count (xs : List (Option Choice)) :
    (pack xs).1.length + (pack xs).2.length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons o tail ih =>
    rcases o with _ | (e | r)
    all_goals simp only [pack,pickAffine,pickClause,List.filterMap_cons,
      List.length_cons] at ih ⊢
    all_goals omega

private theorem summarize_data {ns : Names} {phases positive : Phases} {g : State}
    (hit : summarize (ns,phases,positive) = some g) :
    (chooseAll (ns,phases,positive)).all Option.isSome = true ∧
      g = pack (chooseAll (ns,phases,positive)) := by
  dsimp only [summarize] at hit
  split at hit
  · exact ⟨by assumption,(Option.some.inj hit).symm⟩
  · contradiction

theorem summarize_shape {ns : Names} {phases positive : Phases} {g : State}
    (hit : summarize (ns,phases,positive) = some g) :
    g.1.length + g.2.length ≤ phases.length ∧ Scoped g ns := by
  obtain ⟨_,rfl⟩ := summarize_data hit
  have count := pack_count (chooseAll (ns,phases,positive))
  refine ⟨count.trans (by simpa only [chooseAll,rejected,List.length_map] using
    (List.length_filter_le (fun p => !positive.contains p) phases)),?_,?_⟩
  · intro e member
    obtain ⟨_,_,used⟩ := List.mem_map.mp (mem_affine_pack.mp member)
    exact AffineHull.equations_scope (choose_affine used).1
  · intro r member
    obtain ⟨_,_,used⟩ := List.mem_map.mp (mem_clause_pack.mp member)
    exact hull_shape ns positive r (choose_clause used).1

theorem summarize_affine_width {ns : Names} {phases positive : Phases} {g : State}
    (hit : summarize (ns,phases,positive) = some g) : ∀ e ∈ g.1,e.vars.length ≤ ns.length := by
  obtain ⟨_,rfl⟩ := summarize_data hit
  intro e used
  obtain ⟨_,_,selected⟩ := List.mem_map.mp (mem_affine_pack.mp used)
  exact AffineHull.equations_width (choose_affine selected).1

theorem summarize_exact {ns : Names} {phases positive : Phases} {g : State}
    (hit : summarize (ns,phases,positive) = some g) {p : Pins} (hp : p ∈ phases) :
    Admits g p ↔ p ∈ positive := by
  obtain ⟨all,rfl⟩ := summarize_data hit
  constructor
  · rintro ⟨aff,cnf⟩
    by_contra absent
    have checked : choose (candidates (ns,positive),p) ∈ chooseAll (ns,phases,positive) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,by simpa using absent⟩)
    obtain ⟨answer,found⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ checked)
    have used : some answer ∈ chooseAll (ns,phases,positive) := found ▸ checked
    cases answer with
    | inl e => exact (choose_affine found).2 (aff e (mem_affine_pack.mpr used))
    | inr r => exact Bool.false_ne_true ((choose_clause found).2.symm.trans
        (List.all_eq_true.mp cnf r (mem_clause_pack.mpr used)))
  · intro yes
    refine ⟨?_,List.all_eq_true.mpr ?_⟩
    · intro e used
      obtain ⟨_,_,found⟩ := List.mem_map.mp (mem_affine_pack.mp used)
      exact AffineHull.contains_positive (q := (ns,positive)) yes e (choose_affine found).1
    · intro r used
      obtain ⟨_,_,found⟩ := List.mem_map.mp (mem_clause_pack.mp used)
      exact List.all_eq_true.mp (List.mem_filter.mp (choose_clause found).1).2 p yes

theorem summarize_iff {ns : Names} {phases positive : Phases} (subset : positive ⊆ phases) :
    (summarize (ns,phases,positive)).isSome = true ↔
      ∃ g : State,Scoped g ns ∧ ∀ p ∈ phases,Admits g p ↔ p ∈ positive := by
  constructor
  · intro yes
    obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨g,(summarize_shape found).2,fun _ hp => summarize_exact found hp⟩
  · rintro ⟨g,scope,exactOn⟩
    have all : (chooseAll (ns,phases,positive)).all Option.isSome = true := by
      apply List.all_eq_true.mpr
      intro option used
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
      have absent : p ∉ positive := by simpa using (List.mem_filter.mp hp).2
      apply Option.isSome_iff_ne_none.mpr
      intro failed
      obtain ⟨aff,cnf⟩ := no_choice failed
      have allowed e (used : e ∈ g.1) : e.Holds (AffineHull.bit p) :=
        AffineHull.respects_each_affine aff (scope.1 e used) fun row inPos =>
          ((exactOn row (subset inPos)).mpr inPos).1 e used
      have allowedCnf := hull_implies scope.2
        (fun row inPos => ((exactOn row (subset inPos)).mpr inPos).2) cnf
      exact absent ((exactOn p (List.mem_filter.mp hp).1).mp ⟨allowed,allowedCnf⟩)
    simp [summarize,all]

def fromPhases (k : Nat) (q : State × Names × Phases) : Option State :=
  let answers := replies k (prepare q.1 q.2.1) q.2.2
  if answers.all (fun r => r.2.isSome) then summarize (q.2.1,q.2.2,positives answers) else none

def inspect (k : Nat) (base : CNF Nat) (q : State) (ns : Names) : Option State :=
  (ProjectedPins.run (base,4) ns).bind fun ps => fromPhases k (q,ns,ps)

private theorem inspect_data {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {g : State}
    (hit : inspect k base q ns = some g) :
    ∃ phases,ProjectedPins.run (base,4) ns = some phases ∧
      (replies k (prepare q ns) phases).all (fun r => r.2.isSome) = true ∧
      summarize (ns,phases,positives (replies k (prepare q ns) phases)) = some g := by
  obtain ⟨ps,listed,result⟩ := Option.bind_eq_some_iff.mp hit
  dsimp only [fromPhases] at result
  split at result
  · exact ⟨ps,listed,by assumption,result⟩
  · contradiction

theorem inspect_count {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {g : State}
    (thin : ProjectedPins.Binary base) (hit : inspect k base q ns = some g) :
    g.1.length + g.2.length ≤ 4 ∧ Scoped g ns := by
  obtain ⟨ps,listed,_,done⟩ := inspect_data hit
  obtain ⟨count,scope⟩ := summarize_shape done
  exact ⟨count.trans (ProjectedPins.run_some thin listed).2,scope⟩

theorem stamp_reads {ns : Names} {a : Nat → Bool} {v : Nat} (hv : v ∈ ns) :
    AffineHull.bit (ns.map fun n => (n,a n)) v = a v := by
  apply Bool.eq_iff_iff.mpr
  rw [AffineHull.bit,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨n,_,same⟩
    have eq := congrArg Prod.fst same
    change n = v at eq
    subst n
    exact congrArg Prod.snd same
  · exact fun yes => ⟨v,hv,Prod.ext rfl yes⟩

theorem inspect_exact {k : Nat} {base : CNF Nat} {q : State} {ns : Names} {g : State}
    (thin : ProjectedPins.Binary base) (binary : ProjectedPins.Binary q.2)
    (hit : inspect k base q ns = some g) {a : Nat → Bool} (valid : base.eval a = true) :
    Model g a ↔ Extends q ns a := by
  obtain ⟨ps,listed,answered,done⟩ := inspect_data hit
  let p := ns.map fun v => (v,a v)
  have present : p ∈ ps := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin ns p).mpr ⟨a,valid,rfl⟩
  let saved := prepare q ns
  have test : (p,phase k saved p) ∈ replies k saved ps := List.mem_map_of_mem present
  obtain ⟨b,reply⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp answered _ test)
  change phase k saved p = some b at reply
  have inScope : ∀ l ∈ p,l.1 ∈ ns := by simp [p]
  have localAnswer := phase_exact binary inScope reply
  have holds : g.1.Holds (AffineHull.bit p) ↔ g.1.Holds a := by
    have scope := (summarize_shape done).2.1
    apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => stamp_reads (scope e he hv))]
  have reads : Admits g p ↔ Model g a := by
    unfold Admits Model
    rw [holds,accepts_exact (fun r hr => ((summarize_shape done).2.2 r hr).2) a]
  rw [← reads,summarize_exact done present,positives_iff present,reply,Option.some.injEq,localAnswer]
  simp [Extends,p]

def offer (k : Nat) (s : State) (b : Names) : Option MixedPacket :=
  let q := localState s b
  if q.1.isEmpty then none else
    (inspect k (outsideRows s.2 b) q (ports s b)).map (b,·)

def select (k : Nat) (s : State) : Option MixedPacket :=
  if fits s.2 then (sites s.1).findSome? (offer k s) else none

def advance (k : Nat) (s : State) : Option State := (select k s).map (replaceMixed s)

theorem advance_exact {k : Nat} {s t : State} (found : advance k s = some t) :
    Satisfiable t ↔ Satisfiable s := by
  obtain ⟨p,selected,rfl⟩ := Option.map_eq_some_iff.mp found
  have thin : ProjectedPins.Binary s.2 := by
    unfold select at selected
    split at selected
    · rename_i okay
      exact fun r hr => of_decide_eq_true (List.all_eq_true.mp okay r hr)
    · contradiction
  have fit : fits s.2 = true := List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  rw [select,ite_eq_left fit] at selected
  obtain ⟨b,used,hit⟩ := List.exists_of_findSome?_eq_some selected
  dsimp only [offer] at hit
  split at hit
  · contradiction
  · obtain ⟨g,good,rfl⟩ := Option.map_eq_some_iff.mp hit
    have point (a : Nat → Bool) := replaceMixed_project used (fun _ valid =>
      inspect_exact (fun r hr => thin r (mem_outside.mp hr).1) (fun r hr => thin r (mem_local.mp hr).1)
        good valid) a
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨w,_,valid⟩ := (point a).mp model
      exact ⟨w,valid⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(point a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

def finishMixed (k rank : Nat) (s : State) : Option Bool :=
  (Relative.solve k s).orElse fun _ => AffineRelativeBasis.solveRank rank s

def solveClosed (k rank : Nat) (s : State) : Option Bool :=
  (finish s).orElse fun _ => (advance k s).bind (finishMixed k rank)

def solve (k rank : Nat) (s : State) : Option Bool :=
  if fits s.2 then solveClosed k rank (Relative.close k s) else none

def solveSignals (k rank : Nat) (f : Formula) : Option Bool := solve k rank (compile f)

theorem finishMixed_exact {k rank : Nat} {s : State} {b : Bool} (hit : finishMixed k rank s = some b) :
    b = true ↔ Satisfiable s := by
  cases previous : Relative.solve k s with
  | some old =>
    have same : old = b := Option.some.inj (by simpa only [finishMixed,previous,Option.orElse_some] using hit)
    subst b
    exact Relative.solve_exact previous
  | none =>
    have done : AffineRelativeBasis.solveRank rank s = some b := by
      simpa only [finishMixed,previous,Option.orElse_none] using hit
    exact AffineRelativeBasis.solveRank_exact done

theorem solveClosed_exact {k rank : Nat} {s : State} {b : Bool} (thin : ProjectedPins.Binary s.2)
    (hit : solveClosed k rank s = some b) : b = true ↔ Satisfiable s := by
  cases previous : finish s with
  | some old =>
    have same : old = b := Option.some.inj (by simpa only [solveClosed,previous,Option.orElse_some] using hit)
    subst b
    exact finish_exact thin previous
  | none =>
    have next : (advance k s).bind (finishMixed k rank) = some b := by
      simpa only [solveClosed,previous,Option.orElse_none] using hit
    obtain ⟨t,found,answer⟩ := Option.bind_eq_some_iff.mp next
    exact (finishMixed_exact answer).trans (advance_exact found)

theorem solve_exact {k rank : Nat} {s : State} {b : Bool} (hit : solve k rank s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solve at hit
  split at hit
  · rename_i okay
    have thin : ProjectedPins.Binary s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp okay r hr)
    have closed := Relative.iter_valid k s.1.length thin
    exact (solveClosed_exact closed.1 hit).trans closed.2
  · contradiction

theorem solveSignals_exact {k rank : Nat} {f : Formula} {b : Bool} (hit : solveSignals k rank f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solve_exact hit).trans (compile_exact f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary
