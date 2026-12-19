import ResidualHornSharedProductFactoredTransversalTriangleOverlapPeel

/-! Condition on a row being false and charge only the models of the
    remaining clauses inside that affine slice. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ConditionalMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Covered deny deny_exact worlds mem_worlds nonempty_worlds rejected
  bad weight weight_exact scopeOf eqnsScope cnfScope rejected_lt_worlds)
open AffineClauseVolume.BoundedOverlap (shallow shallow_exact singleWeight doubleWeight coverage_exact)
open OverlapPeel (Width Uses ExactCharge BoundedCharge totalWith total_with_exact)

set_option maxRecDepth 19000
set_option maxHeartbeats 5500000

abbrev Row := OverlapPeel.Row

def condition (F : Equations) (c : Row) : Equations := deny c ++ F

def pairSurvival (q : Query) : Option Nat :=
  if shallow q then some (min (64 + doubleWeight q - singleWeight q) 64) else none

def survival (q : Query) : Option Nat :=
  ((OverlapPeel.total q).map (64 - ·)).orElse fun _ => pairSurvival q

def conditionalCharge (F : Equations) (c : Row) (rest : CNF Nat) : Option Nat :=
  let B := condition F c
  if XORSAT.solve B then (survival (B,rest)).map (weight 3 F c * ·) else some 0

def charge (F : Equations) (c : Row) (rest : CNF Nat) : Option Nat :=
  ((OverlapPeel.charge F c rest).map (8 * ·)).orElse fun _ => conditionalCharge F c rest

def solve (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    if AffineClauseVolume.fits q then (totalWith charge q).map (fun n => decide (n < 512)) else none
  else some false

def solveCNF (f : CNF Nat) : Option Bool :=
  (solve ([],f)).orElse fun _ => OverlapPeel.solveCNF f

noncomputable def surviving (s : Finset Nat) (F : Equations) (f : CNF Nat) : Finset (AffineClauseVolume.Bits s) :=
  (worlds s F).filter fun a => f.eval (AffineClauseVolume.extend s a) = true

theorem condition_exact (F : Equations) (c : Row) (a : Assignment) :
    (condition F c).Holds a ↔ c.eval a = false ∧ F.Holds a := by
  have split : (condition F c).Holds a ↔ (deny c).Holds a ∧ F.Holds a := by
    simp only [condition,AffineSystem.Holds,List.forall_mem_append]
  rw [split,deny_exact]

theorem condition_scope {s : Finset Nat} {F : Equations} {c : Row}
    (scope : Covered s F) (names : ∀ l ∈ c,l.1 ∈ s) : Covered s (condition F c) := by
  intro r used v hv
  rcases List.mem_append.mp used with d | base
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp d
    have eq : v = l.1 := by simpa [AffineClauseLearning.pin,AffineClauseVolume.opposite] using hv
    exact eq.symm ▸ names l hl
  · exact scope r base v hv

theorem condition_worlds (s : Finset Nat) (F : Equations) (c : Row) :
    worlds s (condition F c) = bad s F c := by
  classical
  ext a
  simp only [mem_worlds,condition_exact,bad,Finset.mem_filter,and_comm]

theorem rejected_partition (s : Finset Nat) (F : Equations) (c : Row) (rest : CNF Nat) :
    (rejected s F (c::rest)).card =
      (surviving s (condition F c) rest).card + (rejected s F rest).card := by
  classical
  let yes := surviving s (condition F c) rest
  let no := rejected s F rest
  have partition : rejected s F (c::rest) = yes ∪ no := by
    ext a
    have sides : rest.eval (AffineClauseVolume.extend s a) = false ∨
        rest.eval (AffineClauseVolume.extend s a) = true := by cases rest.eval (AffineClauseVolume.extend s a) <;> simp
    simp only [yes,no,surviving,rejected,Finset.mem_union,Finset.mem_filter,mem_worlds,
      condition_exact,CNF.eval_cons,Bool.and_eq_false_iff]
    tauto
  have separate : Disjoint yes no := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Bool.false_ne_true ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp ha).2)
  rw [partition,Finset.card_union_of_disjoint separate]

private theorem split_mass (s : Finset Nat) (F : Equations) (f : CNF Nat) :
    (rejected s F f).card + (surviving s F f).card = (worlds s F).card := by
  classical
  simpa only [rejected,surviving,Bool.not_eq_false] using
    (worlds s F).card_filter_add_card_filter_not (fun a => f.eval (AffineClauseVolume.extend s a) = false)

theorem pair_survival_exact {s : Finset Nat} {F : Equations} {f : CNF Nat} {w : Nat}
    (scope : Covered s F) (uses : Uses s f) (width : Width f) (live : XORSAT.Satisfiable F)
    (hit : pairSurvival (F,f) = some w) :
    w * (worlds s F).card = 64 * (surviving s F f).card := by
  by_cases gate : shallow (F,f) = true
  · have exact_ := coverage_exact scope uses width ((shallow_exact (F,f)).mp gate)
    have positive := Finset.card_pos.mpr ((nonempty_worlds scope).mpr live)
    have split := split_mass s F f
    have balance : singleWeight (F,f) * (worlds s F).card + 64 * (surviving s F f).card =
        (64 + doubleWeight (F,f)) * (worlds s F).card := by
      rw [Nat.add_mul,exact_]
      omega
    have remaining : (64 + doubleWeight (F,f) - singleWeight (F,f)) * (worlds s F).card =
        64 * (surviving s F f).card := by
      rw [Nat.sub_mul,← balance]
      omega
    have bounded : 64 + doubleWeight (F,f) - singleWeight (F,f) ≤ 64 := by
      apply Nat.le_of_mul_le_mul_right _ positive
      rw [remaining]
      omega
    have same : 64 + doubleWeight (F,f) - singleWeight (F,f) = w := by
      simpa [pairSurvival,gate,Nat.min_eq_left bounded] using hit
    rwa [same] at remaining
  · simp [pairSurvival,gate] at hit

theorem survival_exact {s : Finset Nat} {F : Equations} {f : CNF Nat} {w : Nat}
    (scope : Covered s F) (uses : Uses s f) (width : Width f) (live : XORSAT.Satisfiable F)
    (hit : survival (F,f) = some w) :
    w * (worlds s F).card = 64 * (surviving s F f).card := by
  cases h : OverlapPeel.total (F,f) with
  | none => exact pair_survival_exact scope uses width live (by simpa [survival,h] using hit)
  | some mass =>
    have eq : 64 - mass = w := by simpa [survival,h] using hit
    have exact_ : mass * (worlds s F).card = 64 * (rejected s F f).card :=
      total_with_exact (scale := 64) OverlapPeel.charge_exact scope uses width h
    have split := split_mass s F f
    rw [← eq,Nat.sub_mul,exact_]
    omega

theorem survival_bound {q : Query} {w : Nat} (hit : survival q = some w) : w ≤ 64 := by
  cases h : OverlapPeel.total q with
  | some m =>
    have eq : 64 - m = w := by simpa [survival,h] using hit
    exact eq ▸ Nat.sub_le 64 m
  | none =>
    by_cases gate : shallow q = true
    · have eq : min (64 + doubleWeight q - singleWeight q) 64 = w := by
        simpa [survival,h,pairSurvival,gate] using hit
      exact eq ▸ min_le_right ..
    · simp [survival,h,pairSurvival,gate] at hit

theorem lift_survival {s : Finset Nat} {F : Equations} {c : Row} {rest : CNF Nat} {units m : Nat}
    (scope : Covered s F) (names : ∀ l ∈ c,l.1 ∈ s) (width : c.length ≤ 3)
    (measure : m * (worlds s (condition F c)).card = units * (surviving s (condition F c) rest).card) :
    (weight 3 F c * m) * (worlds s F).card + (8*units) * (rejected s F rest).card =
      (8*units) * (rejected s F (c::rest)).card := by
  have fraction : weight 3 F c * (worlds s F).card = 8 * (worlds s (condition F c)).card := by
    rw [condition_worlds]
    exact weight_exact s 3 F c scope names width
  have lifted : (weight 3 F c * m) * (worlds s F).card =
      (8*units) * (surviving s (condition F c) rest).card := by
    calc
      _ = m * (weight 3 F c * (worlds s F).card) := by ring
      _ = 8 * (m * (worlds s (condition F c)).card) := by rw [fraction]; ring
      _ = _ := by rw [measure]; ring
  rw [lifted,rejected_partition s F c rest,Nat.mul_add]

theorem conditional_charge_exact : ExactCharge 512 conditionalCharge := by
  intro s F c rest w scope uses width hit
  let B := condition F c
  have cut := rejected_partition s F c rest
  by_cases live : XORSAT.solve B = true
  · have result : (survival (B,rest)).map (weight 3 F c * ·) = some w := by
      simpa only [conditionalCharge,show XORSAT.solve (condition F c) = true from live,ite_true] using hit
    obtain ⟨m,found,rfl⟩ := Option.map_eq_some_iff.mp result
    have names := uses c List.mem_cons_self
    have localScope : Covered s B := condition_scope scope names
    have localMass := survival_exact localScope (fun r hr => uses r (List.mem_cons_of_mem _ hr))
      (fun r hr => width r (List.mem_cons_of_mem _ hr)) ((XORSAT.solve_eq_true_iff B).mp live) found
    exact lift_survival scope names (width c List.mem_cons_self) localMass
  · have failed : ¬ XORSAT.Satisfiable B := fun a => live ((XORSAT.solve_eq_true_iff B).mpr a)
    have zero : 0 = w := by
      have no : ¬ XORSAT.solve (condition F c) = true := live
      simpa [conditionalCharge,no] using hit
    have empty : surviving s B rest = ∅ := by
      classical
      ext a
      constructor
      · intro ha
        have board := mem_worlds.mp (Finset.mem_filter.mp ha).1
        exact (failed ⟨_,board⟩).elim
      · simp
    rw [← zero,cut,empty,Finset.card_empty]
    simp

theorem charge_exact : ExactCharge 512 charge := by
  intro s F c rest w scope uses width hit
  cases trial : OverlapPeel.charge F c rest with
  | none => exact conditional_charge_exact scope uses width (by simpa [charge,trial] using hit)
  | some m =>
    have eq : 8*m = w := by simpa [charge,trial] using hit
    have law := OverlapPeel.charge_exact scope uses width trial
    rw [← eq,show (8*m) * (worlds s F).card + 512 * (rejected s F rest).card =
      8*(m * (worlds s F).card + 64 * (rejected s F rest).card) by ring,law]
    ring

theorem charge_bound : BoundedCharge 512 charge := by
  intro F c rest w hit
  cases trial : OverlapPeel.charge F c rest with
  | some m =>
    have eq : 8*m = w := by simpa [charge,trial] using hit
    have small := OverlapPeel.charge_weight_le trial
    omega
  | none =>
    have paid : conditionalCharge F c rest = some w := by simpa [charge,trial] using hit
    by_cases live : XORSAT.solve (condition F c) = true
    · rw [conditionalCharge,ite_eq_left live] at paid
      obtain ⟨m,found,rfl⟩ := Option.map_eq_some_iff.mp paid
      exact Nat.mul_le_mul (OverlapPeel.weight_le F c 3) (survival_bound found)
    · simp [conditionalCharge,live] at paid
      simp [← paid]

theorem solve_exact {q : Query} {out : Bool} (hit : solve q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases live : XORSAT.solve q.1 = true
  · by_cases width : AffineClauseVolume.fits q = true
    · have done : (totalWith charge q).map (fun n => decide (n < 512)) = some out := by
        simpa [solve,live,width] using hit
      obtain ⟨score,found,rfl⟩ := Option.map_eq_some_iff.mp done
      have on := (XORSAT.solve_eq_true_iff _).mp live
      have pos := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr on)
      have eq := total_with_exact charge_exact (eqnsScope q) (cnfScope q)
        (by simpa [Width,AffineClauseVolume.fits,List.all_eq_true] using width) found
      rw [decide_eq_true_eq,← rejected_lt_worlds]
      constructor
      · intro lt
        have smaller := Nat.mul_lt_mul_of_pos_right lt pos
        rw [eq] at smaller
        omega
      · intro lt
        have smaller := Nat.mul_lt_mul_of_pos_left lt (by decide : 0 < 512)
        rw [← eq] at smaller
        exact Nat.lt_of_mul_lt_mul_right smaller
    · simp [solve,live,width] at hit
  · have eq : false = out := by simpa [solve,live] using hit
    subst out
    exact iff_of_false Bool.false_ne_true (fun ⟨a,board,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩))

theorem solve_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases q : solve ([],f) with
  | none => exact OverlapPeel.solve_cnf_exact (by simpa [solveCNF,q] using hit)
  | some b =>
    have eq : b = out := by simpa [solveCNF,q] using hit
    subst out
    simpa [AffineClauseVolume.Satisfiable,CNF.Satisfiable,AffineSystem.Holds] using solve_exact q

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ConditionalMass
