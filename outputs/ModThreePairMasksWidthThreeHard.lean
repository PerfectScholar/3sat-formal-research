import ResidualScopeGuardStarTriangleFreePacketMasksNative
import ModThreePairMasksSolve

/-! The three-coordinate version of the explicit residual problem already
includes arbitrary 3-SAT. Two forbidden residues express an exact-one row. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.WidthThree

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (board board_exact board_poly triples)
open CoordinateMasks (active BooleanSat)

set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

def excludeTwoResidues (r : Row) : List Row := [⟨r.coeffs,0⟩,⟨r.coeffs,1⟩]

def expand (q : Input) : Input := ⟨q.width,q.rows.flatMap excludeTwoResidues⟩

def accepts (q : Input) : Prop :=
  ∃ a : Nat → Bool, ∀ r ∈ q.rows,value r (seed q.width a) ≠ 2

def Language : Set Input := {q | Width q.width q.rows ∧
  (∀ r ∈ q.rows,(active r.coeffs 0).length ≤ 3) ∧ accepts q}

private theorem two_residues : ∀ x : F,(x - 0 ≠ 2 ∧ x - 1 ≠ 2) ↔ x = 1 := by decide +kernel

theorem expand_eval (q : Input) (a : Nat → Bool) :
    (∀ r ∈ (expand q).rows,value r (seed q.width a) ≠ 2) ↔
      ∀ r ∈ q.rows,dot r.coeffs (seed q.width a) = 1 := by
  simp only [expand,List.forall_mem_flatMap,excludeTwoResidues,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,value]
  exact forall₂_congr fun r _ => two_residues _

private theorem compiled_rhs (f : CNF Nat) : ∀ r ∈ (board f).rows,r.rhs = 1 := by
  intro r hr
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  rfl

private theorem good_bit : ∀ b : Bool,bit b ≠ 2 := by decide +kernel
private theorem read_bit : ∀ x : F,x ≠ 2 → bit (x == 1) = x := by decide +kernel

theorem expand_exact {q : Input} (allOne : ∀ r ∈ q.rows,r.rhs = 1) :
    accepts (expand q) ↔ BooleanSat q := by
  constructor
  · rintro ⟨a,answer⟩
    have held := (expand_eval q a).mp answer
    refine ⟨seed q.width a,by simp [seed],fun r hr => (held r hr).trans (allOne r hr).symm,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact good_bit _
  · rintro ⟨xs,len,model,bits⟩
    let a (i : Nat) := xs.getD i 0 == 1
    have exactSeed : seed q.width a = xs := by
      apply List.ext_getElem (by simp [seed,len])
      intro i hi hx
      have fit : i < q.width := by simpa [seed] using hi
      rw [show (seed q.width a)[i] = bit (a i) by simp [seed,List.getElem_range]]
      simp only [a,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,Option.getD_some]
      exact read_bit _ (bits _ (List.getElem_mem hx))
    refine ⟨a,(expand_eval q a).mpr ?_⟩
    intro r hr
    rw [exactSeed,← allOne r hr]
    exact model r hr

private theorem active_length (cs : List F) (i : Nat) :
    (active cs i).length = (cs.filter (· != 0)).length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    by_cases z : c = 0
    · simpa [active,List.zipIdx_cons,z] using ih (i+1)
    · simpa [active,List.zipIdx_cons,z] using ih (i+1)

private theorem board_width (f : CNF Nat) : Width (board f).width (board f).rows := by
  intro r hr
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
  exact List.length_map _

private theorem board_support (f : CNF Nat) :
    ∀ r ∈ (board f).rows,(active r.coeffs 0).length ≤ 3 := by
  intro r used
  let ts := triples f
  let columns := Periods.Counting.columns ts
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp used
  change (active (columns.map (Periods.Counting.coefficient t)) 0).length ≤ 3
  rw [active_length,List.filter_map,List.length_map]
  let relevant := columns.filter (fun v => Periods.Counting.coefficient t v != 0)
  have scope : relevant ⊆ Periods.Barrier.names t := by
    intro v hv
    have nonzero := bne_iff_ne.mp (List.mem_filter.mp hv).2
    by_contra h
    have names : v ≠ t.1 ∧ v ≠ t.2.1 ∧ v ≠ t.2.2 := by simpa [Periods.Barrier.names] using h
    exact nonzero (by simp [Periods.Counting.coefficient,Periods.Counting.indicator,
      Ne.symm names.1,Ne.symm names.2.1,Ne.symm names.2.2])
  have nd : columns.Nodup := List.nodup_dedup _
  have fit := (nd.filter (fun v => Periods.Counting.coefficient t v != 0)).length_le_of_subset scope
  simpa [relevant,Periods.Barrier.names,Function.comp_def] using fit

theorem expand_shape (f : CNF Nat) :
    Width (expand (board f)).width (expand (board f)).rows ∧
      ∀ r ∈ (expand (board f)).rows,(active r.coeffs 0).length ≤ 3 := by
  constructor
  · intro r hr
    obtain ⟨s,hs,extra⟩ := List.mem_flatMap.mp hr
    simp only [excludeTwoResidues,List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl | rfl <;> exact board_width f s hs
  · intro r hr
    obtain ⟨s,hs,extra⟩ := List.mem_flatMap.mp hr
    simp only [excludeTwoResidues,List.mem_cons,List.not_mem_nil,or_false] at extra
    rcases extra with rfl | rfl <;> exact board_support f s hs

def reduce (f : CNF Nat) : Input := expand (board (toPositiveOneInExactThreeSATThree f))

theorem reduce_exact (f : CNF Nat) : reduce f ∈ Language ↔ f ∈ ThreeSAT := by
  let p := toPositiveOneInExactThreeSATThree f
  have form := expand_shape p
  change Width (expand (board p)).width (expand (board p)).rows ∧
    (∀ r ∈ (expand (board p)).rows,(active r.coeffs 0).length ≤ 3) ∧ accepts (expand (board p)) ↔ f ∈ ThreeSAT
  rw [and_iff_right form.1,and_iff_right form.2,expand_exact (compiled_rhs p)]
  exact (board_exact (exactClauses_toPositiveOneInExactThreeSATThree f)
    (positive_toPositiveOneInExactThreeSATThree f)).trans
    (oneSatisfiable_toPositiveOneInExactThreeSATThree_iff f)

theorem expand_poly : ComputableInPolyTime expand encInput encInput := by
  have width : ComputableInPolyTime Input.width encInput encUnary := by fun_prop
  have getRows : ComputableInPolyTime Input.rows encInput encSystem := by fun_prop
  have emit (c : F) : ComputableInPolyTime (fun r : Row => (⟨r.coeffs,c⟩ : Row)) encRow encRow :=
    rowMk_poly.comp (rowCoeffs_poly.prod (const c))
  have localRows : ComputableInPolyTime excludeTwoResidues encRow encSystem :=
    cons' (emit 0) (cons' (emit 1) (const []))
  have allRows := flatMapWithInput (f := fun (_ : Input) r => excludeTwoResidues r)
    getRows (localRows.comp (snd encInput encRow))
  exact inputMk_poly.comp (width.prod allRows)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encInput :=
  expand_poly.comp (board_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

theorem language_hard : NPHard encInput Language :=
  ThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩

end CanonicalResidual.ModThreeDense.PairMasks.WidthThree

