import ResidualNAEQuadraticCliqueNarrowBand

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand

open Iteration (Feasible)

set_option maxHeartbeats 2400000

abbrev Cell := Nat × Nat

def grid (n mass : Nat) : List Cell :=
  (List.range (n+1)).flatMap (fun k => (List.range (mass+1)).map (k,·))

theorem grid_size (n mass : Nat) : (grid n mass).length = (n+1)*(mass+1) := by
  have size (ks : List Nat) :
      (ks.flatMap (fun k => (List.range (mass+1)).map (k,·))).length = ks.length*(mass+1) := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [grid,size]

theorem mem_grid {n mass : Nat} {p : Cell} : p ∈ grid n mass ↔ p.1 ≤ n ∧ p.2 ≤ mass := by
  rcases p with ⟨k,s⟩
  simp [grid,List.mem_flatMap,List.mem_map]

def enabled (old : List Cell) (d : Nat) (p : Cell) : Bool :=
  old.contains p ||
    (decide (1 ≤ p.1) && decide (d ≤ p.2) && old.contains (p.1-1,p.2-d))

def step (box old : List Cell) (d : Nat) : List Cell := box.filter (enabled old d)

def table (box : List Cell) (ds : List Nat) : List Cell := ds.reverse.foldl (step box) [(0,0)]

@[simp] theorem table_cons (box : List Cell) (d : Nat) (ds : List Nat) :
    table box (d::ds) = step box (table box ds) d := by
  simp [table,List.reverse_cons,List.foldl_append]

theorem table_exact {n mass : Nat} {ds : List Nat} (count : ds.length ≤ n) (light : ds.sum ≤ mass)
    (p : Cell) : p ∈ table (grid n mass) ds ↔ ∃ zs : List Nat, zs.Sublist ds ∧ (zs.length,zs.sum) = p := by
  induction ds generalizing p with
  | nil => simp [table,List.sublist_nil,eq_comm]
  | cons d ds ih =>
    have tailCount : ds.length ≤ n := by simpa using Nat.le_trans (Nat.le_succ ds.length) count
    have tailLight : ds.sum ≤ mass := by simpa using Nat.le_trans (Nat.le_add_left ds.sum d) light
    have old := ih tailCount tailLight
    rw [table_cons,step,List.mem_filter]
    constructor
    · rintro ⟨_,can⟩
      have choice : p ∈ table (grid n mass) ds ∨
          (1 ≤ p.1 ∧ d ≤ p.2) ∧ (p.1-1,p.2-d) ∈ table (grid n mass) ds := by
        simpa only [enabled,Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq,
          List.contains_iff_mem] using can
      rcases choice with skip | ⟨⟨positive,room⟩,keep⟩
      · obtain ⟨zs,hzs,eq⟩ := (old p).mp skip
        exact ⟨zs,hzs.cons d,eq⟩
      · obtain ⟨zs,hzs,eq⟩ := (old _).mp keep
        have card := congrArg Prod.fst eq
        have sum := congrArg Prod.snd eq
        simp only at card sum
        refine ⟨d::zs,hzs.cons_cons d,Prod.ext ?_ ?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [List.sum_cons]
          omega
    · rintro ⟨zs,hzs,rfl⟩
      have enough := hzs.length_le.trans count
      have sum := (List.Sublist.sum_le_sum hzs (fun w _ => Nat.zero_le w)).trans light
      refine ⟨mem_grid.mpr ⟨enough,sum⟩,?_⟩
      simp only [enabled,Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq,List.contains_iff_mem]
      rcases List.sublist_cons_iff.mp hzs with skip | ⟨ys,rfl,keep⟩
      · exact Or.inl ((old _).mpr ⟨zs,skip,rfl⟩)
      · right
        refine ⟨⟨by simp,by simp⟩, (old _).mpr ⟨ys,keep,?_⟩⟩
        simp

def isHalf (ds : List Nat) (p : Cell) : Bool :=
  (2*p.1 == ds.length) && (2*p.2 == ds.sum)

def decideHalf (ds : List Nat) (mass : Nat) : Bool :=
  (table (grid ds.length mass) ds).any (isHalf ds)

theorem decide_half_exact {ds : List Nat} {mass : Nat} (covers : ds.sum ≤ mass) :
    decideHalf ds mass = true ↔ Half ds := by
  rw [decideHalf,List.any_eq_true]
  constructor
  · rintro ⟨p,seen,ok⟩
    obtain ⟨zs,sub,rfl⟩ := (table_exact (le_refl _) covers p).mp seen
    obtain ⟨card,sum⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨zs,sub,beq_iff_eq.mp card,beq_iff_eq.mp sum⟩
  · rintro ⟨zs,sub,card,sum⟩
    exact ⟨(zs.length,zs.sum),(table_exact (le_refl _) covers _).mpr ⟨zs,sub,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr card,beq_iff_eq.mpr sum⟩⟩

def prepare (xs : List Nat) : Nat × List Nat := (baseOf xs,deviations xs)

def admissible (degree : Nat) (q : Nat × List Nat) : Bool :=
  decide (q.2.sum < q.1) && decide (q.2.sum ≤ (q.2.length+1)^degree)

def boundedMass (degree : Nat) (ds : List Nat) : Nat := min ds.sum ((ds.length+1)^degree)

def runPrepared (degree : Nat) (q : Nat × List Nat) : Option Bool :=
  if admissible degree q then some (decideHalf q.2 (boundedMass degree q.2)) else none

def decideWeights (degree : Nat) (xs : List Nat) : Option Bool := runPrepared degree (prepare xs)

theorem deciding_domain (degree : Nat) (xs : List Nat) :
    (decideWeights degree xs).isSome = admissible degree (prepare xs) := by
  cases h : admissible degree (prepare xs) <;> simp [decideWeights,runPrepared,h]

theorem decide_weights_exact {degree : Nat} {xs : List Nat} {ans : Bool}
    (reply : decideWeights degree xs = some ans) : ans = true ↔ Feasible (partitionEnergy xs) := by
  have ok : admissible degree (prepare xs) = true := by
    rw [← deciding_domain,reply]
    rfl
  have facts : (deviations xs).sum < baseOf xs ∧
      (deviations xs).sum ≤ ((deviations xs).length+1)^degree := by
    have parts := Bool.and_eq_true_iff.mp ok
    exact ⟨of_decide_eq_true parts.1,of_decide_eq_true parts.2⟩
  have cap : (deviations xs).sum ≤ boundedMass degree (deviations xs) := by
    exact le_min (le_refl _) facts.2
  have observed : decideHalf (deviations xs) (boundedMass degree (deviations xs)) = ans := by
    unfold decideWeights runPrepared at reply
    rw [ok] at reply
    exact Option.some.inj reply
  have result := (decide_half_exact cap).trans ((shifted_partition_iff facts.1).symm.trans
    (partition_energy_iff (shift (baseOf xs) (deviations xs))).symm)
  rw [shift_deviations] at result
  simpa only [observed] using result

#print axioms grid_size
#print axioms table_exact
#print axioms deciding_domain
#print axioms decide_weights_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.NarrowBand
