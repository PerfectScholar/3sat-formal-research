import ResidualAffinePhaseMaskGramAlternationClosureNative
import ResidualScopeGuardImplicationTableNative
import ResidualAffineBinaryAbsorptionNative

/-! Learn signed equalities from mutual reachability in one shared binary
implication table. Subsequent closure can then remove the source clauses
before any signed-table expansion. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Eqn)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build path)

def binary (f : CNF Nat) : CNF Nat := f.filter AffineBinaryAbsorption.binary

def roundTrip (o : Oracle) (x y : Nat) (b : Bool) : Bool :=
  path o.2 (x,true) (y,b) && path o.2 (y,b) (x,true)

def compatible (o : Oracle) (x y : Nat) : Bool :=
  roundTrip o x y true || roundTrip o x y false

def representative (o : Oracle) (ns : List Nat) (x : Nat) : Option Nat :=
  ns.find? (compatible o x)

def equality (o : Oracle) (x y : Nat) : Eqn :=
  ⟨[x,y],!roundTrip o x y true⟩

def selected (o : Oracle) (ns : List Nat) (x : Nat) : Eqn :=
  (representative o ns x).elim ⟨[],false⟩ (equality o x)

def chart (o : Oracle) (ns : List Nat) : Equations :=
  if o.1 then [⟨[],true⟩] else ns.map (selected o ns)

def learn (f : CNF Nat) : Equations :=
  let body := binary f
  chart (build body) body.distinctVars

theorem binary_model {f : CNF Nat} {a : Assignment} (on : f.eval a = true) :
    (binary f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun c hc =>
    (CNF.eval_eq_true_iff ..).mp on c (List.mem_filter.mp hc).1

theorem binary_width (f : CNF Nat) : ∀ r ∈ binary f, r.length ≤ 2 :=
  fun _ mem => decide_eq_true_eq.mp (List.mem_filter.mp mem).2

theorem mutual_paths {f : CNF Nat} {x y : Nat} {b : Bool} :
    roundTrip (build f) x y b = true ↔
      GuardImplicationTable.Path f (x,true) (y,b) ∧ GuardImplicationTable.Path f (y,b) (x,true) := by
  simp [roundTrip,build,Bool.and_eq_true,GuardImplicationTable.path_exact]

theorem equality_exact {f : CNF Nat} {a : Assignment} {x y : Nat}
    (model : f.eval a = true) (hit : compatible (build f) x y = true) :
    (equality (build f) x y).Holds a := by
  have use (b : Bool) (m : roundTrip (build f) x y b = true) :
      (a x = true ↔ a y = b) := by
    obtain ⟨there,back⟩ := mutual_paths.mp m
    exact ⟨CNF.eval_of_reach model there,CNF.eval_of_reach model back⟩
  by_cases direct : roundTrip (build f) x y true = true
  · have h := use true direct
    cases hx : a x <;> cases hy : a y <;>
      simp_all [equality,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]
  · have inverse : roundTrip (build f) x y false = true :=
      (Bool.or_eq_true_iff.mp hit).resolve_left direct
    have directFalse := Bool.eq_false_iff.mpr direct
    have h := use false inverse
    cases hx : a x <;> cases hy : a y <;>
      simp_all [equality,AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]

theorem chart_sound {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (ns : List Nat)
    {a : Assignment} (model : f.eval a = true) : (chart (build f) ns).Holds a := by
  have live : (build f).1 = false := by
    apply Bool.eq_false_iff.mpr
    intro clash
    exact (GuardImplicationTable.conflict_exact width).mp clash ⟨a,model⟩
  intro e he
  simp only [chart,live,Bool.false_eq_true,ite_false] at he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  cases h : representative (build f) ns x with
  | none => simp [selected,h,AffineEquation.Holds,Bool.zero_eq_false]
  | some y =>
    have ok : compatible (build f) x y = true := List.find?_some h
    simpa only [selected,h,Option.elim] using equality_exact model ok

theorem learn_sound {f : CNF Nat} {a : Assignment} (model : f.eval a = true) :
    (learn f).Holds a := chart_sound (binary_width _) _ (binary_model model)

theorem chart_size (o : Oracle) (ns : List Nat) : (chart o ns).length ≤ max 1 ns.length := by
  cases h : o.1 <;> simp [chart,h]

theorem learn_size (f : CNF Nat) : (learn f).length ≤ max 1 (binary f).distinctVars.length :=
  chart_size ..

def strengthen (q : Query) : Query := (learn q.2 ++ q.1,q.2)

theorem strengthen_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (strengthen q) a ↔ AffineUnitPropagation.Holds q a := by
  change ((learn q.2 ++ q.1).Holds a ∧ q.2.eval a = true) ↔
    (q.1.Holds a ∧ q.2.eval a = true)
  rw [holds_append]
  exact ⟨fun ⟨⟨_,base⟩,on⟩ => ⟨base,on⟩,
    fun ⟨base,on⟩ => ⟨⟨learn_sound on,base⟩,on⟩⟩

theorem strengthen_prefixes {q : Query} (ready : PrefixRepresentable q) :
    PrefixRepresentable (strengthen q) :=
  Closure.filtered_inherits (keep := fun _ => true) (by simp [strengthen,List.filter_true])
    (fun _ board => ((holds_append ..).mp board).2) (fun _ _ _ _ h => by simp at h) ready

def decide (q : Query) : Option Bool := Closure.decide (strengthen q)

theorem decide_exact {q : Query} {b : Bool} (hit : decide q = some b) :
    b = true ↔ AffineClauseVolume.Satisfiable q :=
  (Closure.decide_exact hit).trans (exists_congr (strengthen_exact q))

theorem close_empty_of_implied {q : Query}
    (all : ∀ a : Assignment, q.1.Holds a → q.2.eval a = true) :
    (RankOneClosure.close q).2 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c used
  have source := (RankOneClosure.iterate_scope q q.2.length).2.1.subset used
  have always (a : Assignment) (on : (RankOneClosure.close q).1.Holds a) :
      c.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp (all a (RankOneClosure.iterate_board q _ a on)) c source
  have admissible : RankOneClosure.Local (RankOneClosure.close q).1 c := by
    refine ⟨⟨[],false⟩,fun a on => ?_⟩
    simp [AffineEquation.Holds,Bool.zero_eq_false,always a on]
  have picked := RankOneClosure.inspect_complete admissible
  rw [(RankOneClosure.no_change_iff _).mp (RankOneClosure.close_fixed q) c used] at picked
  cases picked

theorem decides_of_implied {q : Query}
    (all : ∀ a : Assignment, (strengthen q).1.Holds a → q.2.eval a = true) :
    ∃ b, decide q = some b := by
  have empty := close_empty_of_implied (q := strengthen q) all
  refine (Closure.decide_iff (strengthen q)).mpr ?_
  intro cs pre notEmpty
  rw [empty] at pre
  exact (notEmpty (List.prefix_nil.mp pre)).elim

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication
