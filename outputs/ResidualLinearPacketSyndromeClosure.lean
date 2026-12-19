import ResidualLinearPacketSyndromeNative
import AffineConditionalSyndromeRePairNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Equations)

namespace Algebra
export BooleanWitnessAlgebra.Conditional.Syndrome
  (Blocks Options choices adaptive adaptive_exact adaptive_total_log span cutRank encInstance)
export BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient (Mixed encMixed)
export BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence (neutral_pairs)
end Algebra

open BooleanWitnessAlgebra.Conditional.Syndrome

set_option maxHeartbeats 2800000

def block (rows : Equations) (m : Menu) : Algebra.Options :=
  (Syndrome.choices m).map (charge rows)

private theorem charge_width (rows : Equations) (ks : List Nat) :
    (charge rows ks).length = rows.length := by
  simp [charge,signature]

private theorem target_width (rows : Equations) (ms : Menus) :
    (target rows ms).length = rows.length := by
  simp [target,xorWord,signature]

private theorem nil_is_zero (rows : Equations) : ofList rows.length (charge rows []) = 0 := by
  have eq : charge rows [] = List.replicate rows.length false := by
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      have zero : (r.vars.map (XORSAT.coefficient [])).sum = false := by
        induction r.vars with
        | nil => rfl
        | cons v vs iv => simpa [List.sum_cons,XORSAT.coefficient] using iv
      change (r.vars.map (XORSAT.coefficient [])).sum :: charge rows [] =
        List.replicate (rows.length + 1) false
      rw [zero,ih,List.replicate_succ]
  rw [eq]
  funext i
  rw [ofList,List.getD_eq_getElem _ _ (by simp),List.getElem_replicate]
  rfl

private theorem xor_read {n : Nat} {x y : Word} (hx : x.length = n) (hy : y.length = n) :
    ofList n (xorWord x y) = ofList n x + ofList n y := by
  funext i
  have length : (xorWord x y).length = n := by simp [xorWord,List.length_zipWith,hx,hy]
  have get_lt (w : Word) (hw : w.length = n) : i.val < w.length := hw.symm ▸ i.isLt
  change (xorWord x y).getD i.val false = x.getD i.val false + y.getD i.val false
  rw [List.getD_eq_getElem _ _ (get_lt _ length),List.getD_eq_getElem _ _ (get_lt _ hx),
    List.getD_eq_getElem _ _ (get_lt _ hy)]
  unfold xorWord
  rw [List.getElem_zipWith]

theorem choices_exact (rows : Equations) (ms : Menus) (z : BitString rows.length) :
    z ∈ Algebra.choices rows.length (ms.map (block rows)) ↔
      ∃ ks, Compatible ms ks ∧ ofList rows.length (charge rows ks) = z := by
  induction ms generalizing z with
  | nil =>
    change z = 0 ↔ ∃ ks, ks = [] ∧ ofList rows.length (charge rows ks) = z
    simp [nil_is_zero,eq_comm]
  | cons m ms ih =>
    change (∃ a ∈ block rows m, ∃ y ∈ Algebra.choices rows.length (ms.map (block rows)),
      ofList rows.length a + y = z) ↔ _
    constructor
    · rintro ⟨_,ha,_,hy,he⟩
      rw [block,List.mem_map] at ha
      obtain ⟨a,ha,rfl⟩ := ha
      obtain ⟨b,hb,rfl⟩ := (ih _).mp hy
      refine ⟨a ++ b,⟨a,ha,b,hb,rfl⟩,?_⟩
      rwa [charge_append,xor_read (charge_width rows a) (charge_width rows b)]
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,he⟩
      refine ⟨charge rows a,List.mem_map_of_mem ha,_,(ih _).mpr ⟨b,hb,rfl⟩,?_⟩
      rwa [charge_append,xor_read (charge_width rows a) (charge_width rows b)] at he

def pack (rows : Equations) (m : Menu) : _root_.BooleanWitnessAlgebra.Conditional.Syndrome.DensePair.Pair :=
  (block rows m,[charge rows []])

def staged (ms : Menus) : Algebra.Mixed :=
  let rows := Batch.fullBoard ms
  (target rows ms,ms.map (pack rows),[])

private theorem width_injective {n : Nat} {x y : Word} (hx : x.length = n)
    (hy : y.length = n) (h : ofList n x = ofList n y) : x = y := by
  rw [← ofFn_ofList hx,← ofFn_ofList hy,h]

theorem staged_exact {ms : Menus} (nd : (allEdges ms).Nodup) :
    PairClosure.HasSum (staged ms) ↔ ∃ bits p, Fits (select ms bits) p := by
  let rows := Batch.fullBoard ms
  change ofList (target rows ms).length (target rows ms) ∈ Algebra.choices (target rows ms).length
    (_root_.BooleanWitnessAlgebra.Conditional.Syndrome.DensePair.unpack (ms.map (pack rows)) ++ []) ↔ _
  have packed : ms.map (pack rows) = (ms.map (block rows)).map (fun b => (b,[charge rows []])) := by
    rw [List.map_map]
    rfl
  rw [target_width,List.append_nil,packed,Algebra.neutral_pairs _ _ (nil_is_zero rows),
    choices_exact]
  apply Iff.trans _ (Syndrome.exact nd)
  exact exists_congr (fun ks => and_congr_right fun _ =>
    ⟨width_injective (charge_width rows ks) (target_width rows ms),congrArg _⟩)

def closed (ms : Menus) : _root_.BooleanWitnessAlgebra.Conditional.Syndrome.Instance :=
  PairClosure.asInstance (PairClosure.close (staged ms))

theorem closed_exact {ms : Menus} (nd : (allEdges ms).Nodup) :
    RePair.HasSum (closed ms) ↔ ∃ bits p, Fits (select ms bits) p :=
  (PairClosure.close_exact _).trans (staged_exact nd)

def attempt (ms : Menus) : Option Bool := RePair.automatic (closed ms)

theorem attempt_sound {ms : Menus} {v : Bool} (nd : (allEdges ms).Nodup)
    (out : attempt ms = some v) : v = true ↔ ∃ bits p, Fits (select ms bits) p :=
  (RePair.automatic_exact out).trans (closed_exact nd)

theorem attempt_total_cut {ms : Menus}
    (small : let q := closed ms; ∀ i ≤ q.2.length,
      Algebra.cutRank (Algebra.span q.1.length (q.2.take i).flatten)
        (Algebra.span q.1.length (q.2.drop i).flatten) ≤
          Nat.log 2 ((Algebra.encInstance q).length+1)) : ∃ b, attempt ms = some b := by
  obtain ⟨b,hb⟩ := Algebra.adaptive_total_log small
  exact ⟨b,RePair.withFallback_retains Algebra.adaptive (fun h => Algebra.adaptive_exact h) hb⟩

def attemptCNF (f : CNF Nat) : Option Bool := attempt (menusFor f)

theorem attemptCNF_sound {f : CNF Nat} {v : Bool} (out : attemptCNF f = some v) :
    v = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  exact (attempt_sound nd out).trans ((exists_congr fun bits => (learn_none nd bits).symm).trans
    (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.Closure

