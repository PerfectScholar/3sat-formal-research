import ResidualImplicationSyndromeHistoryScaffoldNative

/-! Ground each scaffold-feasible phase before local rank and private-label trials. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Grounded

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open AffineBinaryAbsorption (binary)

namespace Local
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (Replies positives finishPacket finish_packet_poly)
end Local

namespace Hull
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (accepts accepts_exact summarize summarize_output hull_shape finish finish_poly)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
  (stamp)
end Hull

abbrev Phase := Clause Nat
abbrev Phases := ProjectedPins.Candidates

set_option maxHeartbeats 1600000
set_option maxRecDepth 15500

def recover (k : Nat) (q : Query) : Option Bool :=
  (Components.factor k q [] (XORSAT.labels q.1)).map (fun m => allowed m false)

theorem recover_exact {k : Nat} {q : Query} {b : Bool} (hit : recover k q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨m,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have spec := Components.factor_exact found (fun _ => false)
  simpa [allowed,Accepts,Pins,permits,Partition.Holds,Satisfiable] using spec

def phase (k : Nat) (q : Query) (p : Phase) : Option Bool :=
  let localBoard := Ground.rewrite q p
  (Partition.solve k localBoard).orElse fun _ => recover k localBoard

theorem phase_exact {k : Nat} {q : Query} {p : Phase} {b : Bool}
    (hit : phase k q p = some b) :
    b = true ↔ ∃ a, q.1.Holds a ∧ q.2.eval a = true ∧ Pins p a := by
  have grounded : b = true ↔ Satisfiable (Ground.rewrite q p) := by
    cases previous : Partition.solve k (Ground.rewrite q p) with
    | none => exact recover_exact (by simpa [phase,previous] using hit)
    | some bit =>
      have same : bit = b := by simpa [phase,previous] using hit
      subst b
      exact Partition.solve_exact previous
  exact grounded.trans (exists_congr fun a => Ground.rewrite_exact q p a)

def replies (k : Nat) (q : Query) (ps : Phases) : Local.Replies :=
  ps.map fun p => (p,phase k q p)

theorem positive_iff {k : Nat} {q : Query} {ps : Phases} {p : Phase} (listed : p ∈ ps) :
    p ∈ Local.positives (replies k q ps) ↔ phase k q p = some true := by
  constructor
  · intro found
    obtain ⟨r,hr,same⟩ := List.mem_map.mp found
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hr).1
    exact same ▸ (beq_iff_eq.mp (List.mem_filter.mp hr).2)
  · intro yes
    exact List.mem_map.mpr ⟨(p,phase k q p),
      List.mem_filter.mpr ⟨List.mem_map_of_mem listed,beq_iff_eq.mpr yes⟩,rfl⟩

def inspect (k cap : Nat) (o : Oracle) (q : Query) (ns : Names) : Option (CNF Nat) :=
  (ProjectedPins.Shared.run (o,cap) ns).bind fun ps =>
    Local.finishPacket ns ps (replies k q ps)

theorem inspect_data {k cap : Nat} {o : Oracle} {q : Query} {ns : Names} {g : CNF Nat}
    (found : inspect k cap o q ns = some g) :
    ∃ ps, ProjectedPins.Shared.run (o,cap) ns = some ps ∧
      (replies k q ps).all (fun r => r.2.isSome) = true ∧
      Hull.summarize ns ps (Local.positives (replies k q ps)) = some g := by
  obtain ⟨ps,listed,done⟩ := Option.bind_eq_some_iff.mp found
  simp only [Local.finishPacket] at done
  split at done
  · exact ⟨ps,listed,by assumption,done⟩
  · contradiction

theorem inspect_budget {k cap : Nat} {o : Oracle} {q : Query} {ns : Names} {g : CNF Nat}
    (found : inspect k cap o q ns = some g) :
    ∃ ps, ProjectedPins.Shared.run (o,cap) ns = some ps ∧ (replies k q ps).length ≤ cap := by
  obtain ⟨ps,listed,_,_⟩ := inspect_data found
  exact ⟨ps,listed,by simpa only [replies,List.length_map] using
    (ProjectedPins.Shared.run_shape listed).1⟩

theorem inspect_width {k cap : Nat} {o : Oracle} {q : Query} {ns : Names} {g : CNF Nat}
    (found : inspect k cap o q ns = some g) : ProjectedPins.Binary g := by
  obtain ⟨_,_,_,done⟩ := inspect_data found
  obtain ⟨rfl,_⟩ := Hull.summarize_output done
  exact fun r hr => (Hull.hull_shape _ _ r hr).1

theorem inspect_exact {k cap : Nat} {base : CNF Nat} {q : Query} {ns : Names} {g : CNF Nat}
    (found : inspect k cap (GuardImplicationTable.build base) q ns = some g)
    (thin : ProjectedPins.Binary base) {a : Nat → Bool} (model : base.eval a = true) :
    g.eval a = true ↔ Sites.Extends q ns a := by
  obtain ⟨ps,listed,answered,done⟩ := inspect_data found
  let p := Hull.stamp ns a
  rw [ProjectedPins.Shared.run_eq thin] at listed
  have present : p ∈ ps := (ProjectedPins.run_some thin listed).1.symm ▸
    (ProjectedPins.projection_exact thin ns p).mpr ⟨a,model,rfl⟩
  have tested : (p,phase k q p) ∈ replies k q ps := List.mem_map_of_mem present
  have complete : (phase k q p).isSome = true := List.all_eq_true.mp answered _ tested
  obtain ⟨answer,got⟩ := Option.isSome_iff_exists.mp complete
  obtain ⟨eq,exactOn⟩ := Hull.summarize_output done
  have names : ∀ r ∈ g, ∀ l ∈ r, l.1 ∈ ns :=
    fun r hr => (Hull.hull_shape ns _ r (eq ▸ hr)).2
  rw [← Hull.accepts_exact names a]
  change Hull.accepts g p = true ↔ Sites.Extends q ns a
  rw [exactOn p present,positive_iff present,got,Option.some.injEq,phase_exact got]
  simp [Sites.Extends,Pins,p,Hull.stamp]

def packet (k cap : Nat) (q : Query) (o : Oracle) (global b : Names) : Option (CNF Nat) :=
  inspect k cap o (Sites.piece q b) (Scaffold.ports global b)

def reports (k cap : Nat) (q : Query) (out : Sites.Layout) : List (Option (CNF Nat)) :=
  let table := GuardImplicationTable.build out.2
  let names := out.2.distinctVars
  out.1.map (packet k cap q table names)

theorem finish_exact {k cap : Nat} {q : Query} {g : CNF Nat}
    (thin : ProjectedPins.Binary q.2) (live : XORSAT.Satisfiable q.1)
    (found : Hull.finish (Sites.layout q).2 (reports k cap q (Sites.layout q)) = some g) :
    ProjectedPins.Binary g ∧ (g.Satisfiable ↔ Satisfiable q) := by
  let out := Sites.layout q
  let base := out.2
  let bank := reports k cap q out
  let localPacket := packet k cap q (GuardImplicationTable.build base) base.distinctVars
  have listed {f : CNF Nat} (hf : f ∈ bank.filterMap id) : ∃ b ∈ out.1, localPacket b = some f := by
    have used : some f ∈ bank := by simpa using List.mem_filterMap.mp hf
    exact List.mem_map.mp used
  have thinBase : ProjectedPins.Binary base := Sites.cross_width thin
  change Hull.finish base bank = some g at found
  unfold Hull.finish at found
  split at found
  · rename_i ready
    obtain rfl := Option.some.inj found
    constructor
    · intro r hr
      rcases List.mem_append.mp hr with outside | extra
      · exact thinBase _ outside
      · obtain ⟨f,hf,inside⟩ := List.mem_flatten.mp extra
        obtain ⟨b,_,hit⟩ := listed hf
        exact inspect_width hit _ inside
    · rw [← Sites.regional_sat q live]
      apply exists_congr
      intro a
      change (base ++ (bank.filterMap id).flatten).eval a = true ↔ Sites.RegionalModels q a
      rw [CNF.eval_append,Bool.and_eq_true]
      change (base.eval a = true ∧ CNF.eval a (bank.filterMap id).flatten = true) ↔
        base.eval a = true ∧ ∀ b ∈ out.1, Sites.Extends (Sites.piece q b) (Scaffold.ports base.distinctVars b) a
      refine and_congr_right fun model => ?_
      constructor
      · intro checked b hb
        have used : localPacket b ∈ bank := List.mem_map_of_mem hb
        obtain ⟨f,hit⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ready _ used)
        have hf : f ∈ bank.filterMap id := List.mem_filterMap.mpr ⟨_,used,hit⟩
        apply (inspect_exact hit thinBase model).mp
        exact (CNF.eval_eq_true_iff _ _).mpr fun r hr =>
          (CNF.eval_eq_true_iff _ _).mp checked r (List.mem_flatten.mpr ⟨f,hf,hr⟩)
      · intro locals
        apply (CNF.eval_eq_true_iff _ _).mpr
        intro r hr
        obtain ⟨f,hf,inside⟩ := List.mem_flatten.mp hr
        obtain ⟨b,hb,hit⟩ := listed hf
        exact (CNF.eval_eq_true_iff _ _).mp ((inspect_exact hit thinBase model).mpr (locals b hb)) r inside
  · contradiction

def compile (k cap : Nat) (q : Query) : Option (CNF Nat) :=
  if q.2.all binary then
    if XORSAT.solve q.1 then
      let out := Sites.layout q
      Hull.finish out.2 (reports k cap q out)
    else some [[]]
  else none

theorem compile_exact {k cap : Nat} {q : Query} {f : CNF Nat}
    (hit : compile k cap q = some f) :
    ProjectedPins.Binary f ∧ (f.Satisfiable ↔ Satisfiable q) := by
  by_cases width : q.2.all binary = true
  · have thin : ProjectedPins.Binary q.2 := fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp width r hr)
    by_cases consistent : XORSAT.solve q.1 = true
    · exact finish_exact thin ((XORSAT.solve_eq_true_iff _).mp consistent)
        (by simpa [compile,width,consistent] using hit)
    · have empty : ([[]] : CNF Nat) = f := by simpa [compile,width,consistent] using hit
      subst f
      have dead : ¬ Satisfiable q := fun ⟨a,board,_⟩ =>
        consistent ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩)
      constructor
      · intro r hr
        simp_all
      · simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil,dead]
  · simp [compile,width] at hit

def attempt (k cap : Nat) (q : Query) : Option Bool :=
  (compile k cap q).map fun f => !(GuardImplicationTable.build f).1

theorem attempt_exact {k cap : Nat} {q : Query} {b : Bool} (hit : attempt k cap q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,exact_⟩ := compile_exact found
  have dead : (GuardImplicationTable.build f).1 = true ↔ ¬ f.Satisfiable :=
    GuardImplicationTable.conflict_exact thin
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr dead).trans (not_not.trans exact_)

def prepareCNF (f : CNF Nat) : Query :=
  let q := extract f
  (PhaseJoin.AffineRows.normalize (XORSAT.labels q.1) q.1,q.2)

theorem prepareCNF_exact (f : CNF Nat) :
    Satisfiable (prepareCNF f) ↔ f.Satisfiable := by
  apply exists_congr
  intro a
  exact (and_congr_left fun _ => PhaseJoin.AffineRows.normalize_eval (extract f).1 a).trans
    (extract_exact f a)

def decideCNF (k cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt k cap (prepareCNF f)).orElse fun _ => Scaffold.decideCNF k f

theorem decideCNF_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases new : attempt k cap (prepareCNF f) with
  | none => exact Scaffold.decideCNF_exact (by simpa [decideCNF,new] using hit)
  | some bit =>
    have same : bit = b := by simpa [decideCNF,new] using hit
    subst b
    exact (attempt_exact new).trans (prepareCNF_exact f)

theorem decideCNF_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (prior : Scaffold.decideCNF k f = some b) :
    decideCNF k cap f = some b := by
  cases new : attempt k cap (prepareCNF f) with
  | none => simp [decideCNF,new,prior]
  | some c =>
    have sameAnswer : c = true ↔ b = true :=
      ((attempt_exact new).trans (prepareCNF_exact f)).trans
        (Scaffold.decideCNF_exact prior).symm
    have same : c = b := by cases c <;> cases b <;> simp_all
    simp [decideCNF,new,same]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Grounded
