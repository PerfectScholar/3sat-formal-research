import ResidualImplicationSyndromeLeafHistoryComponentsNative
import ResidualAffineLocalRankSharedScaffold

/-! Keep cross-site binary clauses and compile exact local projections to units. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query Satisfiable)
open AffineBinaryAbsorption (binary)

namespace Sites
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (Layout Extends RegionalModels layout layout_poly piece piece_poly cross_width regional_sat
   affine_region_closed sites incidence)
end Sites

namespace Incidence
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions componentQuery region_agree)
end Incidence

open TwoTerminal.SignedIncidence.Components (discover_nodup)

def ports (global b : Names) : Names := b.filter global.contains

def actual (base : CNF Nat) (b : Names) : Names := ports base.distinctVars b

def reportAt (k : Nat) (q : Query) (global b : Names) : Status :=
  let localBoard := Sites.piece q b
  Components.factor k localBoard (ports global b) (XORSAT.labels localBoard.1)

def project (k : Nat) (q : Query) (base : CNF Nat) (b : Names) : Status :=
  reportAt k q base.distinctVars b

def reports (k : Nat) (q : Query) (out : Sites.Layout) : List Status :=
  let global := out.2.distinctVars
  out.1.map (reportAt k q global)

def emit (base : CNF Nat) (m : Message) : CNF Nat :=
  if m.1 then (attach ([],base) m.2).2 else [[]]

set_option maxHeartbeats 2350000
set_option maxRecDepth 13500

theorem emit_exact (base : CNF Nat) (m : Message) (a : Nat → Bool) :
    (emit base m).eval a = true ↔ base.eval a = true ∧ Accepts m a := by
  rcases m with ⟨b,pins⟩
  cases b
  · simp [emit,Accepts,CNF.eval_cons,Clause.eval_nil]
  · have exact_ := attach_exact ([],base) pins a
    simpa [emit,Accepts,Partition.Holds,AffineSystem.Holds,attach] using exact_

theorem emit_width (base : CNF Nat) (m : Message)
    (thin : ∀ r ∈ base,r.length ≤ 2) : ∀ r ∈ emit base m,r.length ≤ 2 := by
  intro r hr
  rcases m with ⟨b,pins⟩
  cases b
  · have empty : r = [] := by simpa [emit] using hr
    simp [empty]
  · change r ∈ (pins.map fun l => [l]) ++ base at hr
    rcases List.mem_append.mp hr with units | old
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp units
      simp
    · exact thin r old

theorem project_exact {k : Nat} {s : Query} {base : CNF Nat} {b : Names} {m : Message}
    (hit : project k s base b = some m) (a : Nat → Bool) :
    Accepts m a ↔ Sites.Extends (Sites.piece s b) (actual base b) a := by
  simpa [permits,Partition.Holds,Sites.Extends,actual,and_assoc] using
    (Components.factor_exact hit a)

theorem report_exact {k : Nat} {q : Query} {m : Message}
    (found : Components.combine (reports k q (Sites.layout q)) = some m) (a : Nat → Bool) :
    (emit (Sites.layout q).2 m).eval a = true ↔ Sites.RegionalModels q a := by
  rw [emit_exact]
  have local_ := Components.combine_exact (ps := (Sites.layout q).1)
    (report := project k q (Sites.layout q).2)
    (P := fun b => Sites.Extends (Sites.piece q b) (actual (Sites.layout q).2 b) a)
    a (fun _ _ _ hit => project_exact hit a) found
  change ((Sites.layout q).2.eval a = true ∧ Accepts m a) ↔ _
  rw [local_]
  rfl

private theorem local_labels {q : Query} {b : Names} (inSite : b ∈ (Sites.layout q).1)
    {v : Nat} (used : v ∈ XORSAT.labels (Sites.piece q b).1) :
    v ∈ b ∧ v ∈ XORSAT.labels q.1 := by
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp used
  have owned := List.mem_filter.mp he
  exact ⟨Sites.affine_region_closed inSite owned.1 owned.2 hv,
    XORSAT.mem_labels.mpr ⟨e,owned.1,hv⟩⟩

theorem private_trial_budget (q : Query) :
    ((Sites.layout q).1.map fun b => (XORSAT.labels (Sites.piece q b).1).length).sum ≤
      (XORSAT.labels q.1).length := by
  let bs := (Sites.layout q).1
  let used := bs.flatMap (fun b => XORSAT.labels (Sites.piece q b).1)
  have distinct : bs.Nodup := discover_nodup (Incidence.componentQuery (Sites.incidence q.1))
  have nodup : used.Nodup := by
    change (bs.flatMap _).Nodup
    rw [List.Nodup,List.pairwise_flatMap]
    refine ⟨fun b _ => XORSAT.nodup_labels _,?_⟩
    apply distinct.imp_of_mem
    intro b r hb hr off u hu v hv same
    subst v
    exact off (Incidence.region_agree hb hr (local_labels hb hu).1 (local_labels hr hv).1)
  have subset : used ⊆ XORSAT.labels q.1 := by
    intro v used
    obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp used
    exact (local_labels hb hv).2
  rw [← List.length_flatMap]
  exact nodup.length_le_of_subset subset

def compile (k : Nat) (q : Query) : Option (CNF Nat) :=
  if q.2.all binary then
    if XORSAT.solve q.1 then
      let out := Sites.layout q
      (Components.combine (reports k q out)).map (emit out.2)
    else some [[]]
  else none

theorem compile_exact {k : Nat} {q : Query} {f : CNF Nat} (hit : compile k q = some f) :
    (∀ r ∈ f, r.length ≤ 2) ∧ (f.Satisfiable ↔ Satisfiable q) := by
  by_cases width : q.2.all binary = true
  · have narrow : ∀ r ∈ q.2, r.length ≤ 2 := fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp width r hr)
    by_cases consistent : XORSAT.solve q.1 = true
    · have reported : (Components.combine (reports k q (Sites.layout q))).map
          (emit (Sites.layout q).2) = some f := by simpa [compile,width,consistent] using hit
      obtain ⟨msg,known,rfl⟩ := Option.map_eq_some_iff.mp reported
      exact ⟨emit_width _ msg (Sites.cross_width narrow),
        (exists_congr (report_exact known)).trans
          (Sites.regional_sat q ((XORSAT.solve_eq_true_iff _).mp consistent))⟩
    · have empty : ([[]] : CNF Nat) = f := by simpa [compile,width,consistent] using hit
      subst f
      have dead : ¬ Satisfiable q := fun ⟨a,board,_⟩ =>
        consistent ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩)
      constructor
      · intro r hr
        simp_all
      · simp [CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil,dead]
  · simp [compile,width] at hit

def attempt (k : Nat) (q : Query) : Option Bool :=
  (compile k q).map TwoSAT.solve

theorem attempt_exact {k : Nat} {q : Query} {b : Bool} (hit : attempt k q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,exact_⟩ := compile_exact found
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin]
  exact exact_

def solve (k : Nat) (q : Query) : Option Bool :=
  (Partition.solve k q).orElse fun _ => attempt k q

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (hit : solve k q = some b) :
    b = true ↔ Satisfiable q := by
  cases prior : Partition.solve k q with
  | none => exact attempt_exact (by simpa [solve,prior] using hit)
  | some bit =>
    have same : bit = b := by simpa [solve,prior] using hit
    subst b
    exact Partition.solve_exact prior

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  (solve k (extract f)).orElse fun _ => Partition.decideCNF k f

theorem decideCNF_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases reduced : solve k (extract f) with
  | none => exact Partition.decideCNF_exact (by simpa [decideCNF,reduced] using hit)
  | some c =>
    have same : c = b := by simpa [decideCNF,reduced] using hit
    subst b
    exact (solve_exact reduced).trans (exists_congr (extract_exact f))

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
