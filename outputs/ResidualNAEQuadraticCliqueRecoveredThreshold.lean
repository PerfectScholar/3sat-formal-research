import ResidualNAEQuadraticCliqueRecover

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover

open Cslib.Logic.PL
open Iteration (Feasible)
open NarrowBand (Cell shift)

set_option maxHeartbeats 2700000

abbrev Query := (Nat × List Nat) × Int

def selectedWeight (base : Nat) (p : Cell) : Nat := base*p.1 + p.2

def imbalance (q : Query) (p : Cell) : Int :=
  2*(selectedWeight q.1.1 p : Int) - (selectedWeight q.1.1 (q.1.2.length,q.1.2.sum) : Int)

def within (q : Query) (p : Cell) : Bool := decide ((imbalance q p)^2 ≤ q.2)

def runGrid (q : Query) (mass : Nat) : Bool :=
  let ds := q.1.2
  (NarrowBand.table (NarrowBand.grid ds.length mass) ds).any (within q)

def allowed (degree : Nat) (ds : List Nat) : Bool := decide (ds.sum ≤ (ds.length+1)^degree)

def decideBand (degree : Nat) (q : Query) : Option Bool :=
  if q.2 < 0 then some false
  else if allowed degree q.1.2 then some (runGrid q (NarrowBand.boundedMass degree q.1.2))
  else none

def FeasibleBand (q : Query) : Prop :=
  ∃ ys : List Nat, ys.Sublist q.1.2 ∧
    (2*((shift q.1.1 ys).sum : ℚ) - ((shift q.1.1 q.1.2).sum : ℚ))^2 ≤ (q.2 : ℚ)

private theorem within_exact (q : Query) (ys : List Nat) :
    within q (ys.length,ys.sum) = true ↔
      (2*((shift q.1.1 ys).sum : ℚ) - ((shift q.1.1 q.1.2).sum : ℚ))^2 ≤ (q.2 : ℚ) := by
  have read : (imbalance q (ys.length,ys.sum) : ℚ) =
      2*((shift q.1.1 ys).sum : ℚ) - ((shift q.1.1 q.1.2).sum : ℚ) := by
    simp only [imbalance,selectedWeight,NarrowBand.shift_sum,Int.cast_sub,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast]
  rw [within,decide_eq_true_eq,← read]
  exact_mod_cast Iff.rfl

theorem run_grid_exact {q : Query} {mass : Nat} (cover : q.1.2.sum ≤ mass) :
    runGrid q mass = true ↔ FeasibleBand q := by
  rw [runGrid,List.any_eq_true]
  constructor
  · rintro ⟨p,hit,ok⟩
    obtain ⟨ys,sub,rfl⟩ := (NarrowBand.table_exact (le_refl _) cover p).mp hit
    exact ⟨ys,sub,(within_exact q ys).mp ok⟩
  · rintro ⟨ys,sub,ok⟩
    exact ⟨(ys.length,ys.sum),(NarrowBand.table_exact (le_refl _) cover _).mpr ⟨ys,sub,rfl⟩,
      (within_exact q ys).mpr ok⟩

theorem band_exact {degree : Nat} {q : Query} {ans : Bool} (h : decideBand degree q = some ans) :
    ans = true ↔ FeasibleBand q := by
  by_cases negative : q.2 < 0
  · have result : false = ans := Option.some.inj (by simpa [decideBand,negative] using h)
    rw [← result]
    constructor
    · simp
    · rintro ⟨ys,_,bound⟩
      have below : (q.2 : ℚ) < 0 := by exact_mod_cast negative
      linarith only [bound,below,sq_nonneg (2*((shift q.1.1 ys).sum : ℚ) - ((shift q.1.1 q.1.2).sum : ℚ))]
  · cases ok : allowed degree q.1.2 with
    | false => simp [decideBand,negative,ok] at h
    | true =>
      have exactCover : q.1.2.sum ≤ NarrowBand.boundedMass degree q.1.2 :=
        le_min (le_refl _) (of_decide_eq_true ok)
      have result : runGrid q (NarrowBand.boundedMass degree q.1.2) = ans :=
        Option.some.inj (by simpa [decideBand,negative,ok] using h)
      rw [← result]
      exact run_grid_exact exactCover

def weightsQuery (target : Int) (ws : List VertexWeight) : Query :=
  (NarrowBand.prepare (ws.map Prod.snd),target+(diagonal ws : Int))

theorem weights_query_exact {ws : List VertexWeight} (unique : (ws.map Prod.fst).Nodup) (t : Int) :
    FeasibleBand (weightsQuery t ws) ↔ Feasible (t,weightedRows ws) := by
  let raw := ws.map Prod.snd
  let base := NarrowBand.baseOf raw
  let ds := NarrowBand.deviations raw
  have all : shift base ds = raw := NarrowBand.shift_deviations raw
  rw [feasible_weighted_iff_sublist unique]
  change (∃ ys : List Nat, ys.Sublist ds ∧
      (2*((shift base ys).sum : ℚ)-((shift base ds).sum : ℚ))^2 ≤ ((t+(diagonal ws : Int) : Int) : ℚ)) ↔ _
  rw [Int.cast_add,Int.cast_natCast,all]
  constructor
  · rintro ⟨ys,sub,ok⟩
    have mapped : (shift base ys).Sublist (shift base ds) := sub.map (base+·)
    rw [all] at mapped
    exact ⟨shift base ys,mapped,ok⟩
  · rintro ⟨zs,sub,ok⟩
    have cover : zs.Sublist (shift base ds) := all.symm ▸ sub
    obtain ⟨ys,h,rfl⟩ := List.sublist_map_iff.mp cover
    exact ⟨ys,h,ok⟩

def recover (e : Energy) : Option (List VertexWeight) :=
  let c := Budget.normalize e
  recoverOn c.2 (liveNames c.2)

def fast (degree : Nat) (e : Energy) : Option Bool :=
  let c := Budget.normalize e
  (recoverOn c.2 (liveNames c.2)).bind (fun ws => decideBand degree (weightsQuery c.1 ws))

def run (degree : Nat) (e : Energy) : Option Bool :=
  (fast degree e).orElse (fun _ => CliqueBalance.run e)

def solve (degree : Nat) (f : CNF Nat) : Option Bool := (compile f).bind (run degree)

theorem fast_exact {degree : Nat} {e : Energy} {ans : Bool} (h : fast degree e = some ans) :
    ans = true ↔ Feasible e := by
  let c := Budget.normalize e
  change (recoverOn c.2 (liveNames c.2)).bind (fun ws => decideBand degree (weightsQuery c.1 ws)) = some ans at h
  cases selected : recoverOn c.2 (liveNames c.2) with
  | none => simp [selected] at h
  | some ws =>
    have reply : decideBand degree (weightsQuery c.1 ws) = some ans := by
      simpa [selected] using h
    obtain ⟨names,_,_,perm⟩ := recover_exact (Fixed.normalize_canonical e) selected
    have nodup : (ws.map Prod.fst).Nodup := names.symm ▸ Iteration.live_nodup c.2
    have same : Feasible (c.1,weightedRows ws) ↔ Feasible c := by
      apply exists_congr
      intro a
      change energyCost a (weightedRows ws) ≤ (c.1 : ℚ) ↔ energyCost a c.2 ≤ (c.1 : ℚ)
      have cost : energyCost a c.2 = energyCost a (weightedRows ws) := (perm.map (couplingCost a)).sum_eq
      rw [cost]
    exact (band_exact reply).trans ((weights_query_exact nodup c.1).trans (same.trans (Budget.normalize_feasible e)))

theorem run_exact {degree : Nat} {e : Energy} {ans : Bool} (h : run degree e = some ans) :
    ans = true ↔ Feasible e := by
  cases found : fast degree e with
  | none => exact CliqueBalance.run_exact (by simpa only [run,found,Option.orElse_none] using h)
  | some out =>
    have eq : out = ans := Option.some.inj (by simpa only [run,found,Option.orElse_some] using h)
    exact fast_exact (eq ▸ found)

theorem solve_exact {degree : Nat} {f : CNF Nat} {ans : Bool} (h : solve degree f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases loaded : compile f with
  | none => simp [solve,loaded] at h
  | some e =>
    have result : run degree e = some ans := by simpa [solve,loaded] using h
    rw [run_exact result]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a loaded).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a loaded).2.mpr ha⟩⟩

#print axioms feasible_weighted_iff_sublist
#print axioms run_grid_exact
#print axioms weights_query_exact
#print axioms fast_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover
