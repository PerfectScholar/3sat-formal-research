import ResidualAffineObservationRankShared
import ResidualAffineObservationConditionedNative

/-! Admit a cut when its distinct residual packets fit a strict rank budget. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 2600000
set_option maxRecDepth 14500

abbrev Plan := List Nat × Menus

def charge (k : Nat) (ms : Menus) : Nat := powerMass k (keys ms)

private theorem flatten_map_packets (f : Query → Query) (ms : Menus) :
    (ms.map (List.map f)).flatten = ms.flatten.map f := by
  induction ms with
  | nil => rfl
  | cons ps ms ih => simp only [List.map_cons,List.flatten_cons,List.map_append,ih]

theorem menu_mass (k : Nat) (q : Query) (cut : List Nat) :
    powerMass k (menus k q cut).flatten = phaseMass k q cut := by
  let raw := rawMenus k q cut
  change powerMass k (raw.map (List.map (key (pool raw.flatten)))).flatten = _
  rw [flatten_map_packets]
  have equal : ((raw.flatten.map (key (pool raw.flatten))).map (fun p => observationRank p ^ (k+1))) =
      raw.flatten.map (fun p => observationRank p ^ (k+1)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun p hp => congrArg (· ^ (k+1)) (key_rank hp))
  exact (congrArg List.sum equal).trans (phase_mass_flat k q cut)

private theorem sublist_mass {ps qs : List Query} (sub : ps.Sublist qs) (k : Nat) :
    powerMass k ps ≤ powerMass k qs := by
  induction sub with
  | slnil => simp [powerMass]
  | cons p _ ih => simp only [powerMass,List.map_cons,List.sum_cons] at *; omega
  | cons_cons p _ ih => simp only [powerMass,List.map_cons,List.sum_cons] at *; omega

theorem charge_le (k : Nat) (q : Query) (cut : List Nat) :
    charge k (menus k q cut) ≤ phaseMass k q cut :=
  (sublist_mass (List.dedup_sublist _) k).trans (menu_mass k q cut).le

def offer (k : Nat) (q : Query) (cut : List Nat) : Option Plan :=
  if 0 < rank q.1 cut then
    let ms := menus k q cut
    if charge k ms < observationRank q ^ (k+1) then some (cut,ms) else none
  else none

def choose (k : Nat) (q : Query) : Option Plan :=
  (catalogue k q.2.distinctVars).findSome? (offer k q)

theorem offer_sound {k : Nat} {q : Query} {cut : List Nat} {plan : Plan}
    (hit : offer k q cut = some plan) :
    plan = (cut,menus k q cut) ∧ 0 < rank q.1 cut ∧ charge k plan.2 < observationRank q ^ (k+1) := by
  unfold offer at hit
  split at hit
  · rename_i pos
    dsimp only at hit
    split at hit
    · rename_i smaller
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨rfl,pos,smaller⟩
    · contradiction
  · contradiction

theorem choose_sound {k : Nat} {q : Query} {plan : Plan} (hit : choose k q = some plan) :
    plan.2 = menus k q plan.1 ∧ plan.1 ⊆ q.2.distinctVars ∧
    0 < rank q.1 plan.1 ∧ rank q.1 plan.1 ≤ k ∧ charge k plan.2 < observationRank q ^ (k+1) := by
  obtain ⟨cut,selected,reply⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨rfl,pos,smaller⟩ := offer_sound reply
  have ⟨fit,inside,_⟩ := catalogue_exact.mp selected
  exact ⟨rfl,inside,pos,(cutBasis_bound q.1 cut).trans fit,smaller⟩

theorem offer_of_halfBalanced {k : Nat} {q : Query} {cut : List Nat}
    (live : XORSAT.Satisfiable q.1) (inside : cut ⊆ q.2.distinctVars) (fit : rank q.1 cut ≤ k)
    (pos : 0 < rank q.1 cut) (balanced : halfBalanced k q cut = true) :
    offer k q cut = some (cut,menus k q cut) := by
  have credit := phase_mass_strict k live inside pos fit balanced
  have improvement := (charge_le k q cut).trans_lt credit
  simp only [offer,ite_eq_left pos,ite_eq_left improvement]

private theorem weight_of_member {ps : List Query} {p : Query} (used : p ∈ ps) (k : Nat) :
    observationRank p ^ (k+1) ≤ powerMass k ps := by
  induction ps with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

theorem chosen_child_rank_lt {k : Nat} {q p : Query} {plan : Plan}
    (hit : choose k q = some plan) (used : p ∈ keys plan.2) :
    observationRank p < observationRank q := by
  have bound := (weight_of_member used k).trans_lt (choose_sound hit).2.2.2.2
  apply lt_of_not_ge
  intro contrary
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left contrary (k+1))) bound

/-- Direct solver calls go through a single table per cut and are shared across phases. -/
def solveFuel (k cap : Nat) : Nat → Query → Option Bool
  | 0,q => Conditioned.solve k cap q
  | fuel+1,q => (Conditioned.solve k cap q).orElse fun _ =>
    (choose k q).bind fun plan => evaluate (solveFuel k cap fuel) plan.2

theorem solveFuel_exact {k cap fuel : Nat} {q : Query} {b : Bool}
    (hit : solveFuel k cap fuel q = some b) : b = true ↔ Satisfiable q := by
  induction fuel generalizing q b with
  | zero => exact Conditioned.solve_exact hit
  | succ fuel ih =>
    cases first : Conditioned.solve k cap q with
    | some out =>
      have equal : out = b := by simpa [solveFuel,first] using hit
      subst b
      exact Conditioned.solve_exact first
    | none =>
      cases chosen : choose k q with
      | none => simp [solveFuel,first,chosen] at hit
      | some plan =>
        have result : evaluate (solveFuel k cap fuel) plan.2 = some b := by
          simpa only [solveFuel,first,chosen,Option.orElse_none,Option.bind_some] using hit
        obtain ⟨form,_,_,fit,_⟩ := choose_sound chosen
        exact (evaluate_exact (fun _ _ _ h => ih h) result).trans (form ▸ menus_exact fit).symm

theorem solveFuel_retains {k cap fuel : Nat} {q : Query} {b : Bool}
    (hit : Conditioned.solve k cap q = some b) : solveFuel k cap fuel q = some b := by
  cases fuel <;> simp [solveFuel,hit]

def solve (k cap : Nat) (q : Query) : Option Bool := solveFuel k cap (observationRank q) q

theorem solve_exact {k cap : Nat} {q : Query} {b : Bool}
    (hit : solve k cap q = some b) : b = true ↔ Satisfiable q := solveFuel_exact hit

/-- Visit count charges each distinct child once per expanded parent. -/
def visits (k cap : Nat) : Nat → Query → Nat
  | 0,q => if 0 < observationRank q then 1 else 0
  | fuel+1,q =>
    if 0 < observationRank q then
      if (Conditioned.solve k cap q).isSome then 1 else
        match choose k q with
        | none => 1
        | some plan => 1 + ((keys plan.2).map (visits k cap fuel)).sum
    else 0

private theorem mass_bounds {f g : Query → Nat} (ps : List Query) (le : ∀ p ∈ ps, f p ≤ g p) :
    (ps.map f).sum ≤ (ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simpa only [List.map_cons,List.sum_cons] using
      Nat.add_le_add (le _ List.mem_cons_self) (ih fun r hr => le r (List.mem_cons_of_mem _ hr))

theorem visits_bound (k cap fuel : Nat) (q : Query) :
    visits k cap fuel q ≤ observationRank q ^ (k+1) := by
  have one (p : Query) (positive : 0 < observationRank p) : 1 ≤ observationRank p ^ (k+1) := Nat.pow_pos positive
  induction fuel generalizing q with
  | zero =>
    by_cases pos : 0 < observationRank q
    · simpa only [visits,ite_eq_left pos] using one q pos
    · simp [visits,pos]
  | succ fuel ih =>
    by_cases pos : 0 < observationRank q
    · cases first : Conditioned.solve k cap q with
      | some out => simpa [visits,pos,first] using one q pos
      | none =>
        cases found : choose k q with
        | none => simpa [visits,pos,first,found] using one q pos
        | some plan =>
          have weight : ((keys plan.2).map (visits k cap fuel)).sum ≤ charge k plan.2 :=
            mass_bounds _ (fun p _ => ih p)
          have lower := (choose_sound found).2.2.2.2
          simp only [visits,ite_eq_left pos,first,Option.isSome_none,Bool.false_eq_true,ite_false,found]
          omega
    · simp [visits,pos]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared