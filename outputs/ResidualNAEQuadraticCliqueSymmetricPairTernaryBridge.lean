import ResidualNAEQuadraticCliqueSymmetricPairTernaryEliminate
import ResidualNAEQuadraticCliqueSymmetricPairPeel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 2550000

def unaryFactor (es : List Coupling) (p : Key) : Factor :=
  let u := penalty es p
  ((p.1,p.1),(0,0,u,u,u))

def bondFactor (es : List Coupling) (pq : Key × Key) : Factor :=
  let u := 2*bias es pq.1 pq.2
  ((pq.1.1,pq.2.1),(0,0,0,u,-u))

def factors (es : List Coupling) (ps : List Key) : List Factor :=
  ps.map (unaryFactor es) ++
    ((pairs ps).filter (fun pq => bias es pq.1 pq.2 != 0)).map (bondFactor es)

def input (es : List Coupling) (ps : List Key) : State := (0,factors es ps)

def toSpin (x : Int) : Spin := if x = 0 then 0 else if x = 1 then 1 else 2

private theorem signed_toSpin (a : Nat → Bool) (p : Key) :
    signed (toSpin (difference a p)) = difference a p := by
  rcases difference_values a p with h | h | h <;> norm_num [toSpin,signed,h]

private theorem unary_factor_value (es : List Coupling) (p : Key) (a : Assignment) :
    cost a (unaryFactor es p) = penalty es p*(signed (a p.1))^2 := by
  generalize e : a p.1 = x
  change value (unaryFactor es p).2 (a p.1) (a p.1) = _
  rw [e]
  fin_cases x <;> simp [unaryFactor,value,signed]

private theorem bond_factor_value (es : List Coupling) (pq : Key × Key) (a : Assignment) :
    cost a (bondFactor es pq) =
      2*bias es pq.1 pq.2*signed (a pq.1.1)*signed (a pq.2.1) := by
  change value (bondFactor es pq).2 (a pq.1.1) (a pq.2.1) = _
  generalize a pq.1.1 = x
  generalize a pq.2.1 = y
  fin_cases x <;> fin_cases y <;> norm_num [bondFactor,value,signed]

private theorem ignored_zero (es : List Coupling) (xs : List (Key × Key)) (a : Assignment) :
    ((xs.filter (fun pq => bias es pq.1 pq.2 != 0)).map (fun pq => cost a (bondFactor es pq))).sum =
      (xs.map (fun pq => cost a (bondFactor es pq))).sum := by
  induction xs with
  | nil => rfl
  | cons p tail ih =>
    have zero : bias es p.1 p.2 = 0 → cost a (bondFactor es p) = 0 := by
      intro h
      simp [bond_factor_value,h]
    by_cases h : bias es p.1 p.2 = 0
    · simp [h,ih,zero h]
    · simp [h,ih]

private theorem input_value (es : List Coupling) (ps : List Key) (a : Assignment) :
    StateCost (input es ps) a =
      (ps.map (fun p => penalty es p*(signed (a p.1))^2)).sum +
      ((pairs ps).map (fun pq => 2*bias es pq.1 pq.2*signed (a pq.1.1)*signed (a pq.2.1))).sum := by
  simp only [StateCost,input,factors,total,List.map_append,List.sum_append,zero_add,List.map_map,
    Function.comp_def,ignored_zero]
  simp only [unary_factor_value,bond_factor_value]

def readSpins (ps : List Key) (a : Nat → Bool) : Assignment :=
  fun i => ((ps.find? (fun p => p.1 == i)).map (fun p => toSpin (difference a p))).getD 0

private theorem read_value {ps : List Key} (nd : (endpoints ps).Nodup) (a : Nat → Bool)
    {p : Key} (hp : p ∈ ps) : signed (readSpins ps a p.1) = difference a p := by
  have h := Recover.find_key (key := Prod.fst) (firsts_nodup nd) hp
  rw [readSpins,h,Option.map_some,Option.getD_some,signed_toSpin]

theorem input_exact {ps : List Key} (nd : (endpoints ps).Nodup) (es : List Coupling) (a : Nat → Bool) :
    StateCost (input es ps) (readSpins ps a) = defectEnergy es ps a := by
  rw [input_value]
  unfold defectEnergy penalty
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [read_value nd a hp]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro pq hp
    rw [read_value nd a (pair_members hp).1,read_value nd a (pair_members hp).2]

private def bits (ps : List Key) (a : Assignment) : List (Nat × Bool) :=
  ps.flatMap (fun p => [(p.1,a p.1 == 1),(p.2,a p.1 == 2)])

private def realize (ps : List Key) (a : Assignment) (i : Nat) : Bool :=
  (((bits ps a).find? (fun r => r.1 == i)).map Prod.snd).getD false

private theorem realize_at {ps : List Key} (nd : (endpoints ps).Nodup) (a : Assignment)
    {p : Key} (hp : p ∈ ps) : difference (realize ps a) p = signed (a p.1) := by
  have keys : ((bits ps a).map Prod.fst).Nodup := by
    simpa only [bits,List.map_flatMap,List.map_cons,List.map_nil,endpoints] using nd
  have fstSeen : (p.1,a p.1 == 1) ∈ bits ps a := List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  have sndSeen : (p.2,a p.1 == 2) ∈ bits ps a := List.mem_flatMap.mpr ⟨p,hp,by simp⟩
  have left : realize ps a p.1 = (a p.1 == 1) := by
    rw [realize,Recover.find_key (key := Prod.fst) keys fstSeen]
    rfl
  have right : realize ps a p.2 = (a p.1 == 2) := by
    rw [realize,Recover.find_key (key := Prod.fst) keys sndSeen]
    rfl
  unfold difference
  rw [left,right]
  generalize a p.1 = x
  fin_cases x <;> decide

theorem input_level_iff {ps : List Key} (nd : (endpoints ps).Nodup) (es : List Coupling) (t : Int) :
    Within (input es ps) t ↔ ∃ a, defectEnergy es ps a ≤ t := by
  constructor
  · rintro ⟨a,ha⟩
    rw [input_value] at ha
    refine ⟨realize ps a,?_⟩
    have unary : ps.map (fun p => penalty es p*(signed (a p.1))^2) =
        ps.map (fun p => -2*lock es p*(difference (realize ps a) p)^2) := by
      apply List.map_congr_left
      intro p hp
      rw [realize_at nd a hp]
      rfl
    have bond : (pairs ps).map (fun pq => 2*bias es pq.1 pq.2*signed (a pq.1.1)*signed (a pq.2.1)) =
        (pairs ps).map (fun pq =>
          2*bias es pq.1 pq.2*difference (realize ps a) pq.1*difference (realize ps a) pq.2) := by
      apply List.map_congr_left
      intro pq h
      rw [realize_at nd a (pair_members h).1,realize_at nd a (pair_members h).2]
    rwa [unary,bond,← defectEnergy] at ha
  · rintro ⟨a,ha⟩
    exact ⟨readSpins ps a,by rwa [input_exact nd es a]⟩

def profileCheck (es : List Coupling) (ps : List Key) : Bool :=
  (minimumValue (input es ps)).elim false (fun m => decide (0 ≤ m))

theorem profile_check_sound {es : List Coupling} {ps : List Key} (nd : (endpoints ps).Nodup)
    (h : profileCheck es ps = true) (a : Nat → Bool) : 0 ≤ defectEnergy es ps a := by
  unfold profileCheck at h
  cases hit : minimumValue (input es ps) with
  | none => simp [hit] at h
  | some m =>
    have min_nonneg : 0 ≤ m := by simpa [hit] using h
    have bound := (minimum_value_exact hit _).mp ((input_level_iff nd es _).mpr ⟨a,le_rfl⟩)
    exact min_nonneg.trans bound

theorem profile_complete_when_resolved {es : List Coupling} {ps : List Key}
    (nd : (endpoints ps).Nodup) {m : Int} (hit : minimumValue (input es ps) = some m) :
    profileCheck es ps = true ↔ ∀ a, 0 ≤ defectEnergy es ps a := by
  constructor
  · exact profile_check_sound nd
  · intro ok
    obtain ⟨a,low⟩ := (input_level_iff nd es m).mp ((minimum_value_exact hit m).mpr le_rfl)
    exact show (minimumValue (input es ps)).elim false (fun z => decide (0 ≤ z)) = true from
      by rw [hit,Option.elim_some,decide_eq_true_eq]; exact (ok a).trans low

def combinedCheck (es : List Coupling) (ps : List Key) : Bool :=
  RootDebit.Peel.iteratedCheck es ps || profileCheck es ps

def recognizeWithProfiles := recognizeWith combinedCheck

theorem recognize_with_profiles_exact {e q : Energy} (h : recognizeWithProfiles e = some q) :
    Feasible q ↔ Feasible e := by
  apply recognize_with_exact _ h
  intro es ps nd safe a
  rcases Bool.or_eq_true_iff.mp safe with old | current
  · exact RootDebit.Peel.iterated_check_sound es ps nd old a
  · exact profile_check_sound nd current a

#print axioms input_exact
#print axioms input_level_iff
#print axioms profile_complete_when_resolved
#print axioms recognize_with_profiles_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile
