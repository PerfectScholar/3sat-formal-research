import ResidualAffineObservationRankPrivateGroupExteriorEliminateNative
import ResidualGuardedParityDelayedSyndromeAffineCoverLower

/-! The paired boundary relation forces a quantitative tradeoff between the
number of clauses and the private ranks of an exact mixed presentation. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.BoundaryLower

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable)
open PrivateGroupMass (locked locked_exact)
open Phases (Input)
open PrivateRank.Components (parts fibre_exact)

set_option maxHeartbeats 1900000
set_option maxRecDepth 17400

open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Symbolic

def ports (n : Nat) : List Nat := List.range (2*n)

def hitPairs (n : Nat) (a : Assignment) : Prop :=
  ∃ i : Nat, i < n ∧ a (2*i) = true ∧ a (2*i+1) = true

def Exact (n : Nat) (q : Query) : Prop :=
  ∀ a : Assignment, Satisfiable (locked q.1 (ports n) a,q.2) ↔ hitPairs n a

theorem blocked_formula (n : Nat) (a : Assignment) :
    (CoverLower.clauses n).eval a = true ↔ ¬ hitPairs n a := by
  rw [CNF.eval_eq_true_iff]
  simp only [CoverLower.clauses,List.forall_mem_map,List.mem_range,hitPairs]
  constructor
  · intro yes witness
    obtain ⟨i,hi,on1,on2⟩ := witness
    have row := yes i hi
    simp [Clause.eval_cons,Literal.eval,on1,on2] at row
  · intro no i hi
    cases h1 : a (2*i) <;> cases h2 : a (2*i+1) <;>
      simp [Clause.eval_cons,Literal.eval,h1,h2]
    exact (no ⟨i,hi,h1,h2⟩).elim

private def setPair (a : Assignment) (i : Nat) : Assignment :=
  fun v => if v = 2*i ∨ v = 2*i+1 then true else a v

theorem board_total {n : Nat} {q : Query} (many : 2 ≤ n) (exact : Exact n q) :
    ∀ a : Assignment, (image q.1 (ports n)).Holds a := by
  intro a
  let left := setPair a 0
  let right := setPair a 1
  let both := setPair left 1
  have hitL : hitPairs n left := ⟨0,by omega,by simp [left,setPair],by simp [left,setPair]⟩
  have hitR : hitPairs n right := ⟨1,by omega,by simp [right,setPair],by simp [right,setPair]⟩
  have hitB : hitPairs n both := ⟨1,by omega,by simp [both,setPair],by simp [both,setPair]⟩
  obtain ⟨x,hx,_⟩ := (exact left).mpr hitL
  obtain ⟨y,hy,_⟩ := (exact right).mpr hitR
  obtain ⟨z,hz,_⟩ := (exact both).mpr hitB
  obtain ⟨onX,readX⟩ := (locked_exact ..).mp hx
  obtain ⟨onY,readY⟩ := (locked_exact ..).mp hy
  obtain ⟨onZ,readZ⟩ := (locked_exact ..).mp hz
  refine (image_exact ..).mpr
    ⟨fun v => x v + y v + z v,AffineWidthTwo.mix3 onX onY onZ,?_⟩
  intro v hv
  change x v + y v + z v = a v
  rw [readX v hv,readY v hv,readZ v hv]
  by_cases l : v = 0 ∨ v = 1
  · have noRight : ¬ (v = 2 ∨ v = 3) := by omega
    simp [left,right,both,setPair,l,noRight]
    cases a v <;> rfl
  · by_cases r : v = 2 ∨ v = 3
    · simp [left,right,both,setPair,l,r]
      cases a v <;> rfl
    · simp [left,right,both,setPair,l,r]
      cases a v <;> rfl

private theorem locked_congr {F : Equations} {ns : List Nat} {a b : Assignment} {g : CNF Nat}
    (same : ∀ v ∈ ns,b v = a v) :
    Satisfiable (locked F ns b,g) ↔ Satisfiable (locked F ns a,g) := by
  unfold Satisfiable
  apply exists_congr
  intro w
  simp only [locked_exact]
  exact and_congr_left fun _ => and_congr_right fun _ =>
    forall₂_congr fun v hv => by rw [same v hv]

def projectedFailures (cap : Nat) (p : Input) : List Equations :=
  (parts p).flatMap fun g => partRegions cap (p.1,g)

theorem projectedFailures_exact {cap : Nat} {p : Input}
    (fits : ∀ g ∈ parts p, (PrivateRank.frame (p.1,g)).2.length ≤ cap)
    (total : ∀ a : Assignment, (image p.1.1 p.1.2).Holds a) (a : Assignment) :
    (∃ O ∈ projectedFailures cap p, O.Holds a) ↔ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  obtain ⟨b,hb,views⟩ := (image_exact ..).mp (total a)
  have assoc (g : CNF Nat) (hg : g ∈ parts p) :
      (∃ O ∈ partRegions cap (p.1,g), O.Holds a) ↔ ¬ Satisfiable (locked p.1.1 p.1.2 b,g) := by
    have compare (O : Equations) (seen : O ∈ partRegions cap (p.1,g)) : O.Holds a ↔ O.Holds b := by
      obtain ⟨D,hD,rfl⟩ := List.mem_map.mp seen
      exact (image_extensional _ _ views).symm
    have transfer : (∃ O ∈ partRegions cap (p.1,g), O.Holds a) ↔
        ∃ O ∈ partRegions cap (p.1,g), O.Holds b :=
      exists_congr fun O => and_congr_right (compare O)
    exact transfer.trans (partRegions_exact (fits g hg) hb)
  rw [← locked_congr views,fibre_exact hb]
  constructor
  · rintro ⟨O,ho,held⟩ lifts
    obtain ⟨g,hg,seen⟩ := List.mem_flatMap.mp ho
    exact ((assoc g hg).mp ⟨O,seen,held⟩) (lifts g hg)
  · intro blocked
    push Not at blocked
    obtain ⟨g,hg,no⟩ := blocked
    obtain ⟨O,seen,held⟩ := (assoc g hg).mpr no
    exact ⟨O,List.mem_flatMap.mpr ⟨g,hg,seen⟩,held⟩

def weight (p : Input) (g : CNF Nat) : Nat :=
  (max 1 g.length)^(2^(PrivateRank.frame (p.1,g)).2.length)

theorem projectedFailures_length {cap : Nat} {p : Input}
    (fits : ∀ g ∈ parts p, (PrivateRank.frame (p.1,g)).2.length ≤ cap) :
    (projectedFailures cap p).length ≤ ((parts p).map (weight p)).sum := by
  rw [projectedFailures,List.length_flatMap]
  have count (bs : List (CNF Nat)) (sub : bs ⊆ parts p) :
      (bs.map (fun g => (partRegions cap (p.1,g)).length)).sum ≤ (bs.map (weight p)).sum := by
    induction bs with
    | nil => simp
    | cons g gs ih =>
      have one : (partRegions cap (p.1,g)).length ≤ weight p g := by
        simpa only [partRegions,List.length_map,weight] using partDenials_bound (fits g (sub List.mem_cons_self))
      exact Nat.add_le_add one (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  exact count _ (fun _ h => h)

theorem mixed_tradeoff {n cap : Nat} {q : Query} (many : 2 ≤ n) (exact : Exact n q)
    (fits : ∀ g ∈ parts ((q.1,ports n),q.2),
      (PrivateRank.frame ((q.1,ports n),g)).2.length ≤ cap) :
    3^n ≤ (((parts ((q.1,ports n),q.2)).map (weight ((q.1,ports n),q.2))).sum)*2^n := by
  let p : Input := ((q.1,ports n),q.2)
  have exactCover (a : Assignment) :
      (∃ E ∈ projectedFailures cap p, E.Holds a) ↔ (CoverLower.clauses n).eval a = true :=
    (projectedFailures_exact fits (board_total many exact) a).trans
      ((not_congr (exact a)).trans (blocked_formula n a).symm)
  have cover := CoverLower.clauses_affine_cover_lower n (projectedFailures cap p) exactCover
  exact cover.trans (Nat.mul_le_mul_right _ (projectedFailures_length fits))

/-- A bound depending only on the number of private parts, number of source
clauses and the largest private rank. The affine board may use auxiliaries. -/
theorem uniform_tradeoff {n cap : Nat} {q : Query} (many : 2 ≤ n) (exact : Exact n q)
    (fits : ∀ g ∈ parts ((q.1,ports n),q.2), (PrivateRank.frame ((q.1,ports n),g)).2.length ≤ cap) :
    3^n ≤ (parts ((q.1,ports n),q.2)).length * (max 1 q.2.length)^(2^cap) * 2^n := by
  let p : Input := ((q.1,ports n),q.2)
  let m := max 1 q.2.length
  have each (g : CNF Nat) (seen : g ∈ parts p) : weight p g ≤ m^(2^cap) := by
    unfold weight
    apply (Nat.pow_le_pow_left ?_ _).trans
    · exact Nat.pow_le_pow_right (by dsimp [m]; omega)
        (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (fits g seen))
    · dsimp [m]
      apply max_le_max_left
      obtain ⟨B,_,rfl⟩ := List.mem_map.mp seen
      unfold PrivateRank.Components.selectPart PrivateRank.Components.tagged
      exact (List.length_map _).trans_le ((List.length_filter_le ..).trans_eq (List.length_map _))
  have sum (xs : List (CNF Nat)) (sub : xs ⊆ parts p) : (xs.map (weight p)).sum ≤ xs.length*m^(2^cap) := by
    induction xs with
    | nil => simp
    | cons g gs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (each _ (sub List.mem_cons_self))
        (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))).trans_eq (Nat.add_comm ..)
  exact (mixed_tradeoff many exact fits).trans (Nat.mul_le_mul_right _ (sum _ (fun _ h => h)))

def sourceSize (q : Query) : Nat := 1 + q.2.vars.length + q.2.length

/-- Even after allowing arbitrarily many affine-boundary auxiliaries, a
uniform bound on each private part rank forces exponential source size
for this family. This is a representation bound for exact fibres. -/
theorem exponential_size_at_fixed_rank {t cap : Nat} {q : Query}
    (positive : 0 < t) (exact : Exact (2*t) q)
    (fits : ∀ g ∈ parts ((q.1,ports (2*t)),q.2),
      (PrivateRank.frame ((q.1,ports (2*t)),g)).2.length ≤ cap) :
    2^t ≤ (sourceSize q)^(2^cap+1) := by
  let p : Input := ((q.1,ports (2*t)),q.2)
  have names : q.2.distinctVars.length ≤ q.2.vars.length :=
    (CNF.nodup_distinctVars q.2).length_le_of_subset (fun _ h => CNF.mem_distinctVars.mp h)
  have reads : (PrivateRank.Components.basis p).length ≤ q.2.vars.length :=
    (cutBasis_bound (PrivateRank.frame p).1.1 q.2.distinctVars).trans names
  have many : (parts p).length ≤ sourceSize q :=
    (PrivateRank.Components.parts_count_le p).trans (by unfold sourceSize; omega)
  have m : max 1 q.2.length ≤ sourceSize q := by unfold sourceSize; omega
  have combined : (parts p).length * (max 1 q.2.length)^(2^cap) ≤ (sourceSize q)^(2^cap+1) := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left m _) many
  have scaled : 2^t*2^(2*t) ≤ 3^(2*t) := by
    calc
      _ = (2*2^2)^t := by rw [Nat.mul_pow,pow_mul]
      _ ≤ (3^2)^t := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul 3 2 t).symm
  have bound := (uniform_tradeoff (by omega : 2 ≤ 2*t) exact fits).trans
    (Nat.mul_le_mul_right _ combined)
  exact Nat.le_of_mul_le_mul_right (scaled.trans bound) (by positivity)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.BoundaryLower

