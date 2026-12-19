import ResidualAffineCoverTwoCutsIteration
import ResidualAffineCoverTwoCutsLearningBarrier

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverClosure (Within)
open AffineCoverTwoCuts (ask cell repeats repeats_exact ask_correct)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 14500
set_option maxHeartbeats 1700000

theorem ask_refutes_iff_closed_inconsistent (q : Query) :
    ask q = some false ↔ ¬ XORSAT.Satisfiable (AffineCoverClosure.close q).1 := by
  let out := AffineCoverClosure.close q
  constructor
  · intro hit live
    change AffineCoverPairClosure.finish out = some false at hit
    unfold AffineCoverPairClosure.finish at hit
    split at hit
    · have wrong : XORSAT.solve out.1 = false := Option.some.inj hit
      rw [(XORSAT.solve_eq_true_iff _).mpr live] at wrong
      exact (by decide : true ≠ false) wrong
    · exact (by decide : (none : Option Bool) ≠ some false) hit
  · intro impossible
    have empty : out.2.isEmpty = true := by
      apply List.isEmpty_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d used
      obtain ⟨a,on⟩ := (AffineCoverClosure.close_residual q used).1
      exact impossible ⟨a,((holds_append ..).mp on).2⟩
    have no : XORSAT.solve out.1 = false :=
      Bool.eq_false_of_not_eq_true fun would => impossible ((XORSAT.solve_eq_true_iff _).mp would)
    change AffineCoverPairClosure.finish out = some false
    simp only [AffineCoverPairClosure.finish,empty,no,ite_true]

theorem ask_refutation_monotone {large small : Query} (base : Within small.1 large.1)
    (contains : large.2 ⊆ small.2) (no : ask large = some false) : ask small = some false := by
  apply (ask_refutes_iff_closed_inconsistent small).mpr
  rintro ⟨a,on⟩
  have smallInside : Within (AffineCoverClosure.close small).1 small.1 :=
    (AffineCoverClosure.round_invariants small small.2.length).1
  have stable : AffineCoverClosure.Stable large.2 (AffineCoverClosure.close small).1 :=
    fun d hd live => AffineCoverClosure.close_stable small d (contains hd) live
  have implies := AffineCoverClosure.close_greatest large (fun a h => base a (smallInside a h)) stable
  exact (ask_refutes_iff_closed_inconsistent large).mp no ⟨a,implies a on⟩

theorem first_bank_exact {q : Query} {d : Equations} : d ∈ (tick (seed q)).2 ↔ d ∈ learn q := by
  refine ⟨?_,fun listed => first_round_contains_learned q listed⟩
  intro used
  have h := (tick_membership.mp used).2
  change d ∈ ([] : Denials) ∨ d ∈ sweep (q.1,q.2 ++ []) (keys q) at h
  obtain ⟨e,he,f,hf,good,eq⟩ := sweep_exact.mp (by simpa only [List.not_mem_nil,false_or,
    List.append_nil] using h : d ∈ sweep (q.1,q.2) (keys q))
  exact learned_exact.mpr ⟨e,he,f,hf,good,eq⟩

theorem first_round_does_not_cover {q : Query} {e f : Eqn}
    (fresh : repeats q e f = false) (unrefuted : ask (cell q e f) ≠ some false) :
    repeats (premise (tick (seed q))) e f = false := by
  apply Bool.eq_false_of_not_eq_true
  intro cover
  obtain ⟨d,used,covers⟩ := (repeats_exact (premise (tick (seed q))) e f).mp cover
  change d ∈ q.2 ++ (tick (seed q)).2 at used
  have within : ∀ a : Assignment,(cell q e f).1.Holds a → d.Holds a := covers
  rcases List.mem_append.mp used with old | discovered
  · have before := (repeats_exact q e f).mpr ⟨d,old,within⟩
    rw [fresh] at before
    exact (by decide : false ≠ true) before
  · obtain ⟨r,_,s,_,proved,rfl⟩ := learned_exact.mp (first_bank_exact.mp discovered)
    have entails : Within (cell q e f).1 (cell q r s).1 := by
      intro a on
      change AffineSystem.Holds ([s,r] ++ q.1) a
      have base := ((holds_append [f,e] q.1 a).mp on).2
      exact (holds_append [s,r] q.1 a).mpr ⟨within a on,base⟩
    exact unrefuted (ask_refutation_monotone entails (fun _ h => h) proved.2.2)

theorem second_round_from_one_certificate {q : Query} {e f r s : Eqn}
    (firstKey : e ∈ keys q) (secondKey : f ∈ keys q)
    (source : [s,r] ∈ learn q) (live : XORSAT.Satisfiable (cell q e f).1)
    (fresh : repeats q e f = false) (unrefuted : ask (cell q e f) ≠ some false)
    (refuted : ask (cell (q.1,q.2 ++ [[s,r]]) e f) = some false) :
    [f,e] ∉ (tick (seed q)).2 ∧ [f,e] ∈ (tick (tick (seed q))).2 := by
  let previous : Stage := tick (seed q)
  have firstOmission : [f,e] ∉ previous.2 := by
    intro found
    obtain ⟨x,_,y,_,good,shape⟩ := learned_exact.mp (first_bank_exact.mp found)
    simp only [List.cons.injEq, and_true] at shape
    obtain ⟨rfl,rfl⟩ := shape
    exact unrefuted good.2.2
  have larger : (q.2 ++ [[s,r]]) ⊆ (premise previous).2 := by
    intro d used
    change d ∈ q.2 ++ previous.2
    rcases List.mem_append.mp used with old | added
    · exact List.mem_append_left _ old
    · obtain rfl := List.mem_singleton.mp added
      exact List.mem_append_right _ (first_round_contains_learned q source)
  have mono : ask (cell (premise previous) e f) = some false :=
    ask_refutation_monotone (large := cell (q.1,q.2 ++ [[s,r]]) e f)
      (small := cell (premise previous) e f) (fun _ h => h) larger refuted
  have certified : Certified (premise previous) e f :=
    ⟨live,first_round_does_not_cover fresh unrefuted,mono⟩
  exact ⟨firstOmission,tick_membership.mpr ⟨pool_exact.mpr ⟨e,firstKey,f,secondKey,rfl⟩,
    Or.inr (sweep_exact.mpr ⟨e,firstKey,f,secondKey,certified,rfl⟩)⟩⟩

theorem no_first_learning_stays_empty {q : Query} (noneLearned : learn q = []) : (finish q).2 = [] := by
  have no : (tick (seed q)).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d seen
    have old := first_bank_exact.mp seen
    rw [noneLearned] at old
    exact List.not_mem_nil old
  have idle : tick (seed q) = seed q := Prod.ext rfl no
  unfold finish
  rw [Function.iterate_fixed idle]
  rfl

private abbrev familyEncode :=
  CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

theorem linear_encoding_stays_empty {f : CNF Nat} (linear : HornPair.LinearThree f) :
    (finish ([],familyEncode f)).2 = [] :=
  no_first_learning_stays_empty (linear_encoding_learns_nothing linear)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration

