import ResidualTernaryAffineHomogeneousHull

/-! A clause pair is the union of its feasible choices of one true literal from each row. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull

open Cslib.Logic.PL Cslib.Complexity

abbrev PairQuery := Equations × (Clause Nat × Clause Nat)

local notation "litPin" => PhaseJoin.AffineClauseLearning.pin

def literalSystems (q : PairQuery) : Systems :=
  q.2.1.flatMap fun l => q.2.2.map fun m => litPin l :: litPin m :: q.1

theorem literalSystems_count (q : PairQuery) :
    (literalSystems q).length = q.2.1.length * q.2.2.length := by
  simp [literalSystems]

theorem literalSystems_exact (q : PairQuery) (a : Assignment) :
    (∃ s ∈ literalSystems q, s.Holds a) ↔
      q.1.Holds a ∧ q.2.1.eval a = true ∧ q.2.2.eval a = true := by
  constructor
  · rintro ⟨s,used,model⟩
    obtain ⟨l,hl,used⟩ := List.mem_flatMap.mp used
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp used
    have hL := (PhaseJoin.AffineClauseLearning.pin_exact l a).mp (model _ List.mem_cons_self)
    have hM := (PhaseJoin.AffineClauseLearning.pin_exact m a).mp (model _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨fun e he => model e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)),
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff ..).mp hL⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨m,hm,(Literal.eval_eq_true_iff ..).mp hM⟩⟩
  · rintro ⟨base,left,right⟩
    obtain ⟨l,hl,hL⟩ := (Clause.eval_eq_true_iff ..).mp left
    obtain ⟨m,hm,hM⟩ := (Clause.eval_eq_true_iff ..).mp right
    refine ⟨_,List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem hm⟩,?_⟩
    simp only [AffineSystem.Holds,List.forall_mem_cons,PhaseJoin.AffineClauseLearning.pin_exact]
    exact ⟨(Literal.eval_eq_true_iff ..).mpr hL,(Literal.eval_eq_true_iff ..).mpr hM,base⟩

def compilePair (ns : Names) (q : PairQuery) : Equations := pack ns (literalSystems q)

theorem pair_pack_exact (ns : Names) (q : PairQuery) (e : Eqn) (scope : e.vars ⊆ ns) :
    ask (compilePair ns q) e = true ↔
      ∀ a : Assignment, q.1.Holds a → q.2.1.eval a = true → q.2.2.eval a = true → e.Holds a := by
  rw [compilePair,ask_exact _ _ _ scope]
  constructor
  · intro law a base left right
    obtain ⟨s,used,ok⟩ := (literalSystems_exact q a).mpr ⟨base,left,right⟩
    exact law s used a ok
  · intro law s used a ok
    obtain ⟨base,left,right⟩ := (literalSystems_exact q a).mp ⟨s,used,ok⟩
    exact law a base left right

theorem pair_recovers_refutation (ns : Names) (q : PairQuery) :
    ask (compilePair ns q) impossible = pairTest q.1 q.2.1 q.2.2 := by
  apply Bool.eq_iff_iff.mpr
  rw [pair_pack_exact _ _ _ (fun _ h => (List.not_mem_nil h).elim),pairTest_exact]
  constructor
  · rintro law ⟨a,base,left,right⟩
    have contra := law a base left right
    simp [impossible,AffineEquation.Holds,Bool.zero_eq_false] at contra
  · intro no a base left right
    exact (no ⟨a,base,left,right⟩).elim

theorem packLive_length (ns : Names) (fs : Systems) :
    (packLive ns fs).length = 1 + ns.length + (fs.map List.length).sum := by
  have rows : fs.zipIdx.map (fun p => p.1.length) = fs.map List.length := by
    change fs.zipIdx.map (List.length ∘ Prod.fst) = _
    rw [← List.map_map,List.zipIdx_map_fst]
  simp only [packLive,List.length_cons,List.length_append,List.length_map,List.length_flatMap,rows]
  omega

private theorem sum_lengths_le (fs : Systems) (k : Nat) (limit : ∀ s ∈ fs, s.length ≤ k) :
    (fs.map List.length).sum ≤ fs.length*k := by
  induction fs with
  | nil => simp
  | cons s fs ih =>
    have bound := limit s List.mem_cons_self
    have rest := ih (fun t ht => limit t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem pair_pack_length (ns : Names) (q : PairQuery) :
    (compilePair ns q).length ≤ 1 + ns.length + q.2.1.length*q.2.2.length*(q.1.length+2) := by
  unfold compilePair pack
  rw [packLive_length]
  apply Nat.add_le_add_left
  refine (sum_lengths_le _ _ (fun s used => ?_)).trans (Nat.mul_le_mul_right _ ?_)
  · have before := (List.mem_filter.mp used).1
    obtain ⟨l,_,other⟩ := List.mem_flatMap.mp before
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp other
    simp only [List.length_cons]
    omega
  · rw [← literalSystems_count]
    exact List.length_filter_le _ _

namespace Fixture

def g : Equations := [⟨[1,2,3],false⟩]

def r : Clause Nat := [(1,true),(2,true)]

def s : Clause Nat := [(1,false),(2,false)]

def control : Clause Nat := [(1,true),(2,false)]

def target : Eqn := ⟨[3],true⟩

def positive : PairQuery := (g,(r,s))

def negative : PairQuery := (g,(r,control))

theorem strict_affine_learning :
    units g [r,s] = [] ∧ XORSAT.solve g = true ∧
      ask (compilePair [1,2,3] positive) target = true ∧
      ask (compilePair [1,2,3] negative) target = false := by
  decide +kernel

theorem positive_has_model :
    ∃ a : Assignment, g.Holds a ∧ r.eval a = true ∧ s.eval a = true := by
  refine ⟨fun v => v == 2 || v == 3,?_⟩
  simp [g,r,s,AffineSystem.Holds,AffineEquation.Holds,Literal.eval,Clause.eval] <;> decide

end Fixture

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
