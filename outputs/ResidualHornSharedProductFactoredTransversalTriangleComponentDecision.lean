import ResidualHornSharedProductFactoredTransversalTriangleComponentMass

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Query Covered worlds rejected weight nonempty_worlds rejected_lt_worlds eqnsScope cnfScope)
open OverlapPeel (Uses Width)

set_option maxRecDepth 19000
set_option maxHeartbeats 3300000

abbrev Measure := Query → Option Ratio

def ExactMeasure (measure : Measure) : Prop :=
  ∀ {s q r}, Covered s q.1 → Uses s q.2 → measure q = some r →
    0 < r.2 ∧ r.1 * (worlds s q.1).card = r.2 * (ConditionalMass.surviving s q.1 q.2).card

def conditionalWith (measure : Measure) (F : Equations) (c : Clause Nat) (rest : CNF Nat) : Option Ratio :=
  let board := ConditionalMass.condition F c
  if XORSAT.solve board then
    (measure (board,rest)).map fun r => (weight 3 F c * r.1,8*r.2)
  else some (0,1)

abbrev conditionalRatio := conditionalWith survival

theorem conditional_with_exact {measure : Measure} (valid : ExactMeasure measure)
    {s : Finset Nat} {F : Equations} {c : Clause Nat} {rest : CNF Nat} {r : Ratio}
    (scope : Covered s F) (uses : Uses s (c::rest)) (width : Width (c::rest))
    (hit : conditionalWith measure F c rest = some r) :
    0 < r.2 ∧ r.1 * (worlds s F).card + r.2 * (rejected s F rest).card =
      r.2 * (rejected s F (c::rest)).card := by
  let board := ConditionalMass.condition F c
  by_cases live : XORSAT.solve (ConditionalMass.condition F c) = true
  · have mapped : (measure (board,rest)).map (fun v => (weight 3 F c * v.1,8*v.2)) = some r := by
      simpa only [conditionalWith,live,ite_true] using hit
    obtain ⟨v,found,rfl⟩ := Option.map_eq_some_iff.mp mapped
    have names := uses c List.mem_cons_self
    have localScope : Covered s board := ConditionalMass.condition_scope scope names
    have ⟨pos,law⟩ := valid localScope
      (fun d hd => uses d (List.mem_cons_of_mem _ hd)) found
    exact ⟨by positivity,ConditionalMass.lift_survival scope names (width c List.mem_cons_self) law⟩
  · have failed : ¬ XORSAT.Satisfiable board := fun a => live ((XORSAT.solve_eq_true_iff board).mpr a)
    have zero : (0,1) = r := by simpa [conditionalWith,live] using hit
    subst r
    have empty : ConditionalMass.surviving s board rest = ∅ := by
      classical
      ext a
      constructor
      · intro ha
        have holds := AffineClauseVolume.mem_worlds.mp (Finset.mem_filter.mp ha).1
        exact (failed ⟨_,holds⟩).elim
      · simp
    rw [ConditionalMass.rejected_partition s F c rest,show
      ConditionalMass.surviving s (ConditionalMass.condition F c) rest = ∅ from empty]
    simp

theorem conditional_ratio_exact {s : Finset Nat} {F : Equations} {c : Clause Nat} {rest : CNF Nat} {r : Ratio}
    (scope : Covered s F) (uses : Uses s (c::rest)) (width : Width (c::rest))
    (hit : conditionalRatio F c rest = some r) :
    0 < r.2 ∧ r.1 * (worlds s F).card + r.2 * (rejected s F rest).card =
      r.2 * (rejected s F (c::rest)).card :=
  conditional_with_exact survival_exact scope uses width hit

def offersWith (measure : Measure) (F : Equations) (f : CNF Nat) : List (Option Ratio) :=
  f.zipIdx.map fun p => conditionalWith measure F p.1 (f.drop (p.2+1))

abbrev offers := offersWith survival

private def sequential (measure : Measure) (F : Equations) : CNF Nat → List (Option Ratio)
  | [] => []
  | c :: rest => conditionalWith measure F c rest :: sequential measure F rest

private theorem offers_aux (measure : Measure) (F : Equations) (pre f : CNF Nat) :
    (f.zipIdx pre.length).map (fun p => conditionalWith measure F p.1 ((pre++f).drop (p.2+1))) =
      sequential measure F f := by
  induction f generalizing pre with
  | nil => rfl
  | cons c rest ih =>
    rw [List.zipIdx_cons,List.map_cons,sequential]
    have dropped : (pre ++ c :: rest).drop (pre.length+1) = rest := by
      simp
    rw [dropped]
    exact congrArg (conditionalWith measure F c rest :: ·) (by simpa [List.append_assoc] using ih (pre++[c]))

private theorem offers_sequential (measure : Measure) (F : Equations) (f : CNF Nat) :
    offersWith measure F f = sequential measure F f := by simpa [offersWith] using offers_aux measure F [] f

def denominator (rs : List Ratio) : Nat := (rs.map Prod.snd).prod

def sumRatios (rs : List Ratio) : Ratio :=
  let D := denominator rs
  ((rs.map fun r => r.1 * (D/r.2)).sum,D)

private theorem sum_cons (r : Ratio) (rs : List Ratio) (positive : 0 < r.2) :
    sumRatios (r::rs) = (r.1*(sumRatios rs).2 + r.2*(sumRatios rs).1,r.2*(sumRatios rs).2) := by
  let D := denominator rs
  have terms : (rs.map fun v => v.1 * (r.2*D/v.2)) =
      (rs.map fun v => r.2*(v.1*(D/v.2))) := by
    apply List.map_congr_left
    intro v hv
    have dvd : v.2 ∣ D := List.dvd_prod (List.mem_map_of_mem hv)
    rw [Nat.mul_div_assoc _ dvd]
    ring
  have sum_scale (k : Nat) (ns : List Nat) : (ns.map (k * ·)).sum = k * ns.sum := by
    induction ns with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.mul_add]
  apply Prod.ext
  · change r.1 * (r.2*D/r.2) + (rs.map fun v => v.1 * (r.2*D/v.2)).sum =
      r.1 * D + r.2 * (rs.map fun v => v.1*(D/v.2)).sum
    rw [Nat.mul_div_cancel_left D positive,terms]
    rw [← sum_scale r.2]
    simp [List.map_map,Function.comp_def]
  · rfl

def report (rs : List (Option Ratio)) : Option Ratio :=
  if rs.all Option.isSome then some (sumRatios (rs.map (·.getD (0,1)))) else none

def totalWith (measure : Measure) (q : Query) : Option Ratio := report (offersWith measure q.1 q.2)

abbrev total := totalWith survival

private theorem sequential_exact {measure : Measure} (valid : ExactMeasure measure)
    {s : Finset Nat} {F : Equations} {f : CNF Nat}
    (scope : Covered s F) (uses : Uses s f) (width : Width f)
    (all : (sequential measure F f).all Option.isSome = true) :
    let r := sumRatios ((sequential measure F f).map (·.getD (0,1)))
    0 < r.2 ∧ r.1*(worlds s F).card = r.2*(rejected s F f).card := by
  induction f with
  | nil => simp [sequential,sumRatios,denominator,rejected,CNF.eval_nil]
  | cons c rest ih =>
    cases h : conditionalWith measure F c rest with
    | none => simp [sequential,h] at all
    | some p =>
      have completed : (sequential measure F rest).all Option.isSome = true := by simpa [sequential,h] using all
      have ⟨pos,step⟩ := conditional_with_exact valid scope uses width h
      let r := sumRatios ((sequential measure F rest).map (·.getD (0,1)))
      have ⟨rPos,acc⟩ : 0 < r.2 ∧ r.1*(worlds s F).card = r.2*(rejected s F rest).card :=
        ih (fun c hc => uses c (List.mem_cons_of_mem _ hc))
          (fun c hc => width c (List.mem_cons_of_mem _ hc)) completed
      simp only [sequential,h,List.map_cons,Option.getD_some,sum_cons p _ pos]
      refine ⟨Nat.mul_pos pos rPos,?_⟩
      change (p.1*r.2 + p.2*r.1)*(worlds s F).card = p.2*r.2*(rejected s F (c::rest)).card
      calc
        _ = r.2*(p.1*(worlds s F).card) + p.2*(r.1*(worlds s F).card) := by ring
        _ = r.2*(p.1*(worlds s F).card + p.2*(rejected s F rest).card) := by rw [acc]; ring
        _ = _ := by rw [step]; ring

theorem total_with_exact {measure : Measure} (valid : ExactMeasure measure)
    {q : Query} {s : Finset Nat} {r : Ratio}
    (scope : Covered s q.1) (uses : Uses s q.2) (width : Width q.2)
    (hit : totalWith measure q = some r) :
    0 < r.2 ∧ r.1*(worlds s q.1).card = r.2*(rejected s q.1 q.2).card := by
  by_cases all : (sequential measure q.1 q.2).all Option.isSome = true
  · have eq : sumRatios ((sequential measure q.1 q.2).map (·.getD (0,1))) = r := by
      simpa [totalWith,offers_sequential,report,all] using hit
    subst r
    exact sequential_exact valid scope uses width all
  · simp [totalWith,offers_sequential,report,all] at hit

theorem total_exact {q : Query} {s : Finset Nat} {r : Ratio}
    (scope : Covered s q.1) (uses : Uses s q.2) (width : Width q.2)
    (hit : total q = some r) :
    0 < r.2 ∧ r.1*(worlds s q.1).card = r.2*(rejected s q.1 q.2).card :=
  total_with_exact survival_exact scope uses width hit

def solveWith (measure : Measure) (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    if AffineClauseVolume.fits q then (totalWith measure q).map fun r => decide (r.1 < r.2) else none
  else some false

abbrev solve := solveWith survival

def solveCNF (f : CNF Nat) : Option Bool :=
  (solve ([],f)).orElse fun _ => ConditionalMass.solveCNF f

theorem solve_with_exact {measure : Measure} (valid : ExactMeasure measure)
    {q : Query} {out : Bool} (hit : solveWith measure q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases live : XORSAT.solve q.1 = true
  · by_cases width : AffineClauseVolume.fits q = true
    · have done : (totalWith measure q).map (fun r => decide (r.1 < r.2)) = some out := by
        simpa [solveWith,live,width] using hit
      obtain ⟨r,found,rfl⟩ := Option.map_eq_some_iff.mp done
      have on := (XORSAT.solve_eq_true_iff _).mp live
      have pos := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr on)
      have ⟨den,eq⟩ := total_with_exact valid (eqnsScope q) (cnfScope q)
        (by simpa [Width,AffineClauseVolume.fits,List.all_eq_true] using width) found
      rw [decide_eq_true_eq,← rejected_lt_worlds]
      constructor
      · intro lt
        have smaller := Nat.mul_lt_mul_of_pos_right lt pos
        rw [eq] at smaller
        exact Nat.lt_of_mul_lt_mul_left smaller
      · intro lt
        have smaller := Nat.mul_lt_mul_of_pos_left lt den
        rw [← eq] at smaller
        exact Nat.lt_of_mul_lt_mul_right smaller
    · simp [solveWith,live,width] at hit
  · have eq : false = out := by simpa [solveWith,live] using hit
    subst out
    exact iff_of_false Bool.false_ne_true (fun ⟨a,board,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩))

theorem solve_exact {q : Query} {out : Bool} (hit : solve q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q :=
  solve_with_exact survival_exact hit

theorem solve_cnf_exact {f : CNF Nat} {out : Bool} (hit : solveCNF f = some out) :
    out = true ↔ f.Satisfiable := by
  cases trial : solve ([],f) with
  | none => exact ConditionalMass.solve_cnf_exact (by simpa [solveCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solveCNF,trial] using hit
    subst out
    simpa [AffineClauseVolume.Satisfiable,CNF.Satisfiable,AffineSystem.Holds] using solve_exact trial

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
