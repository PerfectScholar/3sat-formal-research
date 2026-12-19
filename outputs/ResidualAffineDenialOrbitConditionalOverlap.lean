
import ResidualAffineDenialOrbitOrderedOverlapBanks

/-! Count the disjoint regions in which each denial is the first to hold.
Within each such region the affine base can change which kernels coincide. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ConditionalOverlap

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Denials Query SAT)
open AffineClauseVolume (Bits Covered extend worlds mem_worlds nonempty_worlds)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 17500
set_option maxHeartbeats 4250000

abbrev Job := Equations × Equations × Denials
abbrev Dyadic := Nat × Nat

def condition (p : Job) : Query := (p.2.1 ++ p.1,p.2.2)

def job (q : Query) (j : Nat) : Job := (q.1,q.2.getD j [],q.2.take j)

def branch (p : Job) : Option Dyadic :=
  let child := condition p
  if XORSAT.solve child.1 then
    let banks := OrderedOverlap.compileBanks child
    let cap := OrderedOverlap.precision banks
    let weight := SmallCoverage.mass p.2.1.length (p.1,p.2.1)
    (OrderedOverlap.remainingMass (OrderedOverlap.matrix child.1 banks)).map
      fun numerator => (p.2.1.length + cap,weight * numerator)
  else some (0,0)

def attempts (q : Query) : List (Option Dyadic) :=
  (List.range q.2.length).map fun j => branch (job q j)

def commonExponent (xs : List Dyadic) : Nat := (xs.map Prod.fst).sum

def normalize (n : Nat) (p : Dyadic) : Nat := p.2 * 2^(n-p.1)

def decision (xs : List Dyadic) : Bool :=
  let n := commonExponent xs
  decide ((xs.map (normalize n)).sum < 2^n)

def collect (xs : List (Option Dyadic)) : Option Bool :=
  if xs.all Option.isSome then some (decision (xs.map fun x => x.getD (0,0))) else none

def run (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then collect (attempts q) else some false

noncomputable def covered (s : Finset Nat) (q : Query) : Finset (Bits s) := by
  classical
  exact (worlds s q.1).filter fun a => ∃ d ∈ q.2, d.Holds (extend s a)

theorem mem_covered {s : Finset Nat} {q : Query} {a : Bits s} :
    a ∈ covered s q ↔ q.1.Holds (extend s a) ∧ ∃ d ∈ q.2, d.Holds (extend s a) := by
  classical
  simp [covered,mem_worlds]

theorem branch_exact {s : Finset Nat} {p : Job} {r : Dyadic}
    (base : Covered s p.1) (denial : Covered s p.2.1) (previous : ∀ d ∈ p.2.2, Covered s d)
    (hit : branch p = some r) :
    r.2 * (worlds s p.1).card = 2^r.1 * (OrderedOverlap.survivors s (condition p)).card := by
  classical
  let q := condition p
  let cap := OrderedOverlap.precision (OrderedOverlap.compileBanks q)
  let width := p.2.1.length
  let w := (worlds s p.1).card
  let wc := (worlds s q.1).card
  let keep := (OrderedOverlap.survivors s q).card
  let mass := SmallCoverage.mass width (p.1,p.2.1)
  have scope : Covered s q.1 := DenialRank.covered_append denial base
  by_cases live : XORSAT.solve q.1 = true
  · have atBranch : (OrderedOverlap.remainingMass (OrderedOverlap.matrix q.1 (OrderedOverlap.compileBanks q))).map
        (fun n => (width + cap,mass * n)) = some r := by
      simpa only [branch,← show q = condition p from rfl,live,ite_true] using hit
    obtain ⟨n,checked,rfl⟩ := Option.map_eq_some_iff.mp atBranch
    have cond := OrderedOverlap.remaining_exact q ((XORSAT.solve_eq_true_iff _).mp live) scope previous checked
    have original := SmallCoverage.mass_exact base denial (budget := width) le_rfl
    change n * wc = 2^cap * keep at cond
    change mass * w = 2^width * wc at original
    change (mass * n) * w = 2^(width + cap) * keep
    calc
      (mass*n) * w = (mass*w)*n := by ac_rfl
      _ = 2^width * (n*wc) := by rw [original]; ac_rfl
      _ = 2^(width+cap)*keep := by rw [cond,Nat.pow_add,Nat.mul_assoc]
  · have zero : OrderedOverlap.survivors s q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨_,(OrderedOverlap.mem_survivors.mp ha).1⟩)
    have eq : r = (0,0) := Option.some.inj (by
      simpa only [branch,← show q = condition p from rfl,live,Bool.false_eq_true,ite_false] using hit.symm)
    rw [eq]
    simp [← show q = condition p from rfl,zero]

private theorem job_denial (q : Query) (j : Nat) (hj : j < q.2.length) :
    (job q j).2.1 = q.2[j] := by
  simp [job,List.getD_eq_getElem?_getD,hj]

private theorem prefix_partition (s : Finset Nat) (q : Query) {n : Nat}
    (bound : n ≤ q.2.length) :
    (covered s (q.1,q.2.take n)).card =
      ((List.range n).map fun j => (OrderedOverlap.survivors s (condition (job q j))).card).sum := by
  classical
  induction n with
  | zero => simp [covered]
  | succ i ih =>
    have hi : i < q.2.length := by omega
    let old := covered s (q.1,q.2.take i)
    let fresh := OrderedOverlap.survivors s (condition (job q i))
    have exactUnion : covered s (q.1,q.2.take (i+1)) = old ∪ fresh := by
      ext a
      simp only [old,fresh,mem_covered,Finset.mem_union,OrderedOverlap.mem_survivors,
        condition,job, List.take_succ_eq_append_getElem hi,holds_append, List.mem_append,
        List.mem_singleton]
      have hGet : q.2.getD i [] = q.2[i] := job_denial q i hi
      rw [hGet]
      constructor
      · rintro ⟨fit,d,hd | rfl,yes⟩
        · exact Or.inl ⟨fit,d,hd,yes⟩
        · by_cases other : ∃ g ∈ q.2.take i,g.Holds (extend s a)
          · exact Or.inl ⟨fit,other⟩
          · exact Or.inr ⟨⟨yes,fit⟩,fun g hg h => other ⟨g,hg,h⟩⟩
      · rintro (⟨fit,d,hd,yes⟩ | ⟨⟨yes,fit⟩,_⟩)
        · exact ⟨fit,d,Or.inl hd,yes⟩
        · exact ⟨fit,_,Or.inr rfl,yes⟩
    have disjoint : Disjoint old fresh := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      obtain ⟨_,d,hd,yes⟩ := mem_covered.mp ha
      exact (OrderedOverlap.mem_survivors.mp hb).2 d hd yes
    rw [exactUnion,Finset.card_union_of_disjoint disjoint,List.range_succ]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact congrArg (· + fresh.card) (ih (by omega))

private theorem normalize_exact {n : Nat} {p : Dyadic} {total selected : Nat}
    (valid : p.2 * total = 2^p.1 * selected) (bound : p.1 ≤ n) :
    normalize n p * total = 2^n * selected := by
  calc
    normalize n p * total = (p.2*total) * 2^(n-p.1) := by unfold normalize; ac_rfl
    _ = (2^p.1 * 2^(n-p.1))*selected := by rw [valid]; ac_rfl
    _ = 2^n*selected := by rw [← Nat.pow_add,Nat.add_sub_of_le bound]

theorem collect_exact (q : Query) {s : Finset Nat} (live : XORSAT.Satisfiable q.1)
    (base : Covered s q.1) (denials : ∀ d ∈ q.2, Covered s d) {b : Bool}
    (ok : collect (attempts q) = some b) :
    b = true ↔ (covered s q).card < (worlds s q.1).card := by
  classical
  by_cases pass : (attempts q).all Option.isSome = true
  · let xs := List.range q.2.length
    let part (i : Nat) := (branch (job q i)).getD (0,0)
    let card (i : Nat) := (OrderedOverlap.survivors s (condition (job q i))).card
    let parts := xs.map part
    let cap := commonExponent parts
    let w := (worlds s q.1).card
    have mass (i : Nat) (hi : i ∈ xs) : (part i).2 * w = 2^(part i).1 * card i := by
      have look := List.all_eq_true.mp pass (branch (job q i)) (List.mem_map.mpr ⟨i,hi,rfl⟩)
      cases hit : branch (job q i) with
      | none => simp [hit] at look
      | some p =>
        have h := List.mem_range.mp hi
        have scope : Covered s (job q i).2.1 := by
          rw [job_denial q i h]
          exact denials _ (List.getElem_mem h)
        have scope' : ∀ d ∈ (job q i).2.2, Covered s d := fun d used =>
          denials d (List.mem_of_mem_take used)
        have scaled := branch_exact base scope scope' hit
        change p.2 * w = 2^p.1 * card i at scaled
        simpa only [part,hit,Option.getD_some] using scaled
    have exactN : ((xs.map (fun i => normalize cap (part i))).sum) * w =
        2^cap * ((xs.map card).sum) := by
      rw [← List.sum_map_mul_right,← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro i hi
      have le : (part i).1 ≤ cap := by
        apply List.le_sum_of_mem
        exact List.mem_map.mpr ⟨part i,List.mem_map_of_mem hi,rfl⟩
      exact normalize_exact (mass i hi) le
    have cp : (xs.map card).sum = (covered s q).card := by
      simpa [xs,card,List.take_length] using (prefix_partition s q (n := q.2.length) le_rfl).symm
    have output : b = decision parts := by
      have equalLists : (attempts q).map (fun x => x.getD (0,0)) = parts := by
        simp only [attempts,parts,xs,part,List.map_map,Function.comp_def]
      unfold collect at ok
      simp only [pass,ite_true,equalLists] at ok
      exact (Option.some.inj ok).symm
    have wpos : 0 < w := Finset.card_pos.mpr ((nonempty_worlds base).mpr live)
    have sp : 0 < 2^cap := Nat.pow_pos (by decide)
    rw [output]
    change (decide ((parts.map (normalize cap)).sum < 2^cap) = true) ↔ _
    rw [decide_eq_true_eq,← Nat.mul_lt_mul_right wpos]
    rw [List.map_map]
    change (xs.map (fun i => normalize cap (part i))).sum * w < 2^cap*w ↔ _
    rw [exactN,cp,Nat.mul_lt_mul_left sp]
  · simp [collect,pass] at ok

theorem run_exact {q : Query} {b : Bool} (ok : run q = some b) : b = true ↔ SAT q := by
  classical
  let all := q.1 ++ q.2.flatten
  let s := (XORSAT.labels all).toFinset
  have scope : Covered s all := fun e he v hv =>
    List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)
  have base : Covered s q.1 := fun e he => scope e (List.mem_append_left _ he)
  have denial : ∀ d ∈ q.2, Covered s d := fun d hd e he =>
    scope e (List.mem_append_right _ (List.mem_flatten.mpr ⟨d,hd,he⟩))
  by_cases live : XORSAT.solve q.1 = true
  · have accepted : collect (attempts q) = some b := by simpa [run,live] using ok
    rw [collect_exact q ((XORSAT.solve_eq_true_iff _).mp live) base denial accepted]
    have sub : covered s q ⊆ worlds s q.1 := fun _ ha => mem_worlds.mpr (mem_covered.mp ha).1
    constructor
    · intro fewer
      have proper := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => (Nat.ne_of_lt fewer) (congrArg Finset.card eq)⟩
      obtain ⟨a,hw,hout⟩ := Finset.exists_of_ssubset proper
      exact ⟨_,mem_worlds.mp hw,fun d hd bad => hout (mem_covered.mpr ⟨mem_worlds.mp hw,d,hd,bad⟩)⟩
    · rintro ⟨a,fit,clear⟩
      let r : Bits s := fun v => a v
      have hr : r ∈ worlds s q.1 := (DenialRank.read_world base a).mpr fit
      have outside : r ∉ covered s q := by
        rintro used
        obtain ⟨_,d,hd,bad⟩ := mem_covered.mp used
        exact clear d hd ((DenialRank.read_world (denial d hd) a).mp (mem_worlds.mpr bad))
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => outside (eq.symm ▸ hr)⟩
  · have eq : false = b := by simpa [run,live] using ok
    rw [← eq]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,fit,_⟩
    exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,fit⟩)

#print axioms branch_exact
#print axioms collect_exact
#print axioms run_exact
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ConditionalOverlap
