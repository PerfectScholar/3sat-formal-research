import ResidualNAEQuadraticCliqueScaledRecover
import ResidualNAEQuadraticBudgetMass
import ResidualNAEQuadraticCliqueRecoveredThreshold

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 3400000

theorem compiled_edge_mass {f : CNF Nat} {e : Energy} (h : compile f = some e) :
    absoluteMass (Budget.normalize e).2 ≤ 3*f.length := by
  have before : absoluteMass e.2 ≤ 3*f.length := by
    unfold compile at h
    split at h
    · rw [← Option.some.inj h]
      exact (coalesced_mass _).trans (occurrences_bound f)
    · simp at h
  exact (Budget.transport_edge_mass [] e).trans before

private theorem edge_read_bound (es : List Coupling) (k : Key) : weightAt es k ≤ absoluteMass es := by
  cases found : es.find? (fun r => r.1 == k) with
  | none => simp [weightAt,found]
  | some r =>
    have inside := List.mem_map_of_mem (f := fun row : Coupling => row.2.natAbs) (List.mem_of_find?_eq_some found)
    have le := List.single_le_sum (fun x _ => Nat.zero_le x) r.2.natAbs inside
    simpa [weightAt,found,absoluteMass] using le

theorem score_sum_bound (es : List Coupling) (ns : List Nat) :
    vertexSum (candidate es ns).2 ≤ ns.length*(absoluteMass es)^2 := by
  have read (k : Key) := edge_read_bound es k
  have score_le (x : Nat) : score es (anchorNames ns) x ≤ (absoluteMass es)^2 := by
    unfold score
    split <;> exact (Nat.mul_le_mul (read _) (read _)).trans_eq (pow_two _).symm
  change (((label ns (score es (anchorNames ns))).map Prod.snd).sum) ≤ _
  simp only [label,List.map_map,Function.comp_def]
  calc
    _ ≤ (ns.map (fun _ => (absoluteMass es)^2)).sum := List.sum_le_sum (fun x _ => score_le x)
    _ = _ := by simp [List.map_const',List.sum_replicate]

def limit (clauses vertices : Nat) : Nat := vertices*(3*clauses)^2

theorem compiled_score_bound {f : CNF Nat} {e : Energy} (h : compile f = some e) (ns : List Nat) :
    vertexSum (candidate (Budget.normalize e).2 ns).2 ≤ limit f.length ns.length := by
  have cap := compiled_edge_mass h
  unfold limit
  exact (score_sum_bound _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _))

def canReach (old : List Nat) (w sum : Nat) : Bool :=
  old.contains sum || (decide (w ≤ sum) && old.contains (sum-w))

def reachStep (box old : List Nat) (w : Nat) : List Nat := box.filter (canReach old w)

def reachSums (box xs : List Nat) : List Nat := xs.reverse.foldl (reachStep box) [0]

@[simp] theorem reach_cons (box : List Nat) (w : Nat) (xs : List Nat) :
    reachSums box (w::xs) = reachStep box (reachSums box xs) w := by
  simp [reachSums,List.foldl_append]

theorem reachable_sums_exact {xs : List Nat} {bound : Nat} (fits : xs.sum ≤ bound) (s : Nat) :
    s ∈ reachSums (List.range (bound+1)) xs ↔ ∃ zs : List Nat, zs.Sublist xs ∧ zs.sum = s := by
  induction xs generalizing s with
  | nil => simp [reachSums,List.sublist_nil,eq_comm]
  | cons w xs ih =>
    have tail : xs.sum ≤ bound := (Nat.le_add_left ..).trans fits
    have old := ih tail
    rw [reach_cons,reachStep,List.mem_filter]
    constructor
    · rintro ⟨_,works⟩
      have sides : s ∈ reachSums (List.range (bound+1)) xs ∨
          w ≤ s ∧ s-w ∈ reachSums (List.range (bound+1)) xs := by
        simpa only [canReach,Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq,List.contains_iff_mem] using works
      rcases sides with skip | ⟨wle,take⟩
      · obtain ⟨zs,sub,eq⟩ := (old s).mp skip
        exact ⟨zs,sub.cons w,eq⟩
      · obtain ⟨zs,sub,eq⟩ := (old _).mp take
        exact ⟨w::zs,sub.cons_cons w,by simp only [List.sum_cons,eq]; omega⟩
    · rintro ⟨zs,sub,rfl⟩
      have le := (List.Sublist.sum_le_sum sub (fun n _ => Nat.zero_le n)).trans fits
      refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
      simp only [canReach,Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq,List.contains_iff_mem]
      rcases List.sublist_cons_iff.mp sub with missing | ⟨ys,rfl,keep⟩
      · exact Or.inl ((old _).mpr ⟨zs,missing,rfl⟩)
      · exact Or.inr ⟨by simp,(old _).mpr ⟨ys,keep,by simp⟩⟩

abbrev SumQuery := List Nat × Int

def SumFeasible (q : SumQuery) : Prop :=
  ∃ ys : List Nat, ys.Sublist q.1 ∧ (2*(ys.sum : ℚ) - (q.1.sum : ℚ))^2 ≤ (q.2 : ℚ)

def meets (q : SumQuery) (s : Nat) : Bool := decide ((2*(s : Int) - (q.1.sum : Int))^2 ≤ q.2)

def decideSums (q : SumQuery) (cap : Nat) : Option Bool :=
  if q.2 < 0 then some false
  else if q.1.sum ≤ cap then
    some ((reachSums (List.range (min q.1.sum cap+1)) q.1).any (meets q))
  else none

theorem decide_sums_exact {q : SumQuery} {cap : Nat} {ans : Bool} (h : decideSums q cap = some ans) :
    ans = true ↔ SumFeasible q := by
  by_cases negative : q.2 < 0
  · have no : false = ans := Option.some.inj (by simpa [decideSums,negative] using h)
    rw [← no]
    constructor
    · simp
    · rintro ⟨ys,_,bound⟩
      have below : (q.2 : ℚ) < 0 := by exact_mod_cast negative
      linarith only [below,bound,sq_nonneg (2*(ys.sum : ℚ) - (q.1.sum : ℚ))]
  · by_cases covered : q.1.sum ≤ cap
    · have fit : q.1.sum ≤ min q.1.sum cap := le_min (le_refl _) covered
      have reply : (reachSums (List.range (min q.1.sum cap+1)) q.1).any (meets q) = ans :=
        Option.some.inj (by simpa [decideSums,negative,covered] using h)
      have score_exact (s : Nat) : meets q s = true ↔ (2*(s : ℚ) - (q.1.sum : ℚ))^2 ≤ (q.2 : ℚ) := by
        rw [meets,decide_eq_true_eq]
        exact_mod_cast Iff.rfl
      rw [← reply,List.any_eq_true]
      constructor
      · rintro ⟨s,seen,enough⟩
        obtain ⟨zs,sub,rfl⟩ := (reachable_sums_exact fit s).mp seen
        exact ⟨zs,sub,(score_exact zs.sum).mp enough⟩
      · rintro ⟨zs,sub,enough⟩
        exact ⟨zs.sum,(reachable_sums_exact fit _).mpr ⟨zs,sub,rfl⟩,(score_exact _).mpr enough⟩
    · simp [decideSums,negative,covered] at h

theorem decide_sums_covered {q : SumQuery} {cap : Nat} (covered : q.1.sum ≤ cap) :
    ∃ ans, decideSums q cap = some ans := by
  by_cases negative : q.2 < 0 <;> simp [decideSums,negative,covered]

def makeQuery (t : Int) (fs : Factors) : SumQuery :=
  (fs.2.map Prod.snd,2*(fs.1 : Int)*t+(diagonal fs.2 : Int))

theorem scaled_cost (a : Nat → Bool) (d : Nat) (es : List Coupling) :
    energyCost a (scaleRows d es) = 2*(d : ℚ)*energyCost a es := by
  induction es with
  | nil => simp [energyCost,scaleRows]
  | cons r rs ih =>
    change couplingCost a (scaleRow d r) + energyCost a (scaleRows d rs) =
      2*(d : ℚ)*(couplingCost a r+energyCost a rs)
    rw [ih]
    simp [couplingCost,scaleRow]
    ring

theorem query_exact {e : Energy} {ns : List Nat} {fs : Factors}
    (certificate : Fits e.2 ns fs) (unique : ns.Nodup) :
    SumFeasible (makeQuery e.1 fs) ↔ Feasible e := by
  obtain ⟨positive,keys,_,_,perm⟩ := certificate
  have names : (fs.2.map Prod.fst).Nodup := keys.symm ▸ unique
  have sublist := feasible_weighted_iff_sublist names (2*(fs.1 : Int)*e.1)
  have pure : SumFeasible (makeQuery e.1 fs) ↔ Feasible (2*(fs.1 : Int)*e.1,weightedRows fs.2) := by
    simpa [SumFeasible,makeQuery] using sublist.symm
  refine pure.trans (exists_congr fun a => ?_)
  have mass : energyCost a (scaleRows fs.1 e.2) = energyCost a (weightedRows fs.2) := (perm.map _).sum_eq
  have fact : (0 : ℚ) < 2*(fs.1 : ℚ) := mul_pos (by decide) (by exact_mod_cast positive)
  change energyCost a (weightedRows fs.2) ≤ ((2*(fs.1 : Int)*e.1 : Int) : ℚ) ↔ _
  rw [← mass,scaled_cost,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  exact mul_le_mul_iff_right₀ fact

def fastCanonical (clauses : Nat) (c : Energy) : Option Bool :=
  (recoverOn c.2 (liveNames c.2)).bind (fun fs => decideSums (makeQuery c.1 fs) (limit clauses fs.2.length))

def fastCompiled (clauses : Nat) (e : Energy) : Option Bool := fastCanonical clauses (Budget.normalize e)

def solve (f : CNF Nat) : Option Bool :=
  (compile f).bind (fun e => (fastCompiled f.length e).orElse (fun _ => Recover.run 1 e))

theorem fast_canonical_exact {clauses : Nat} {c : Energy} {ans : Bool} (canon : Fixed.Canonical c.2)
    (h : fastCanonical clauses c = some ans) : ans = true ↔ Feasible c := by
  change (recoverOn c.2 (liveNames c.2)).bind
    (fun fs => decideSums (makeQuery c.1 fs) (limit clauses fs.2.length)) = some ans at h
  cases hfs : recoverOn c.2 (liveNames c.2) with
  | none => simp [hfs] at h
  | some fs =>
    have chosen : decideSums (makeQuery c.1 fs) (limit clauses fs.2.length) = some ans := by simpa [hfs] using h
    exact (decide_sums_exact chosen).trans (query_exact (recover_exact canon hfs) (Iteration.live_nodup _))

theorem fast_compiled_exact {clauses : Nat} {e : Energy} {ans : Bool} (h : fastCompiled clauses e = some ans) :
    ans = true ↔ Feasible e :=
  (fast_canonical_exact (Fixed.normalize_canonical e) h).trans (Budget.normalize_feasible e)

theorem canonical_total {clauses : Nat} {c : Energy} (canon : Fixed.Canonical c.2)
    (mass : absoluteMass c.2 ≤ 3*clauses) (enough : 3 ≤ (liveNames c.2).length)
    (shape : Representable c.2 (liveNames c.2)) : ∃ ans, fastCanonical clauses c = some ans := by
  let ns := liveNames c.2
  let fs := candidate c.2 ns
  have hit : recoverOn c.2 ns = some fs := recover_complete canon (Iteration.live_nodup _) enough shape
  have count : fs.2.length = ns.length := by simp [fs,candidate,label]
  have withinBudget : (makeQuery c.1 fs).1.sum ≤ limit clauses fs.2.length := by
    change vertexSum fs.2 ≤ limit clauses fs.2.length
    rw [count]
    exact (score_sum_bound _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mass _))
  obtain ⟨ans,reply⟩ := decide_sums_covered withinBudget
  refine ⟨ans,?_⟩
  change (recoverOn c.2 ns).bind (fun fs => decideSums (makeQuery c.1 fs) (limit clauses fs.2.length)) = some ans
  simpa [hit] using reply

theorem compiled_total {f : CNF Nat} {e : Energy} (h : compile f = some e)
    (enough : 3 ≤ (liveNames (Budget.normalize e).2).length)
    (shape : Representable (Budget.normalize e).2 (liveNames (Budget.normalize e).2)) :
    ∃ ans, fastCompiled f.length e = some ans :=
  canonical_total (Fixed.normalize_canonical e) (compiled_edge_mass h) enough shape

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases input : compile f with
  | none => simp [solve,input] at h
  | some e =>
    have choose : (fastCompiled f.length e).orElse (fun _ => Recover.run 1 e) = some ans := by
      simpa [solve,input] using h
    have verdict : ans = true ↔ Feasible e := by
      cases first : fastCompiled f.length e with
      | none => exact Recover.run_exact (by simpa only [first,Option.orElse_none] using choose)
      | some out =>
        have same : out = ans := Option.some.inj (by simpa only [first,Option.orElse_some] using choose)
        exact fast_compiled_exact (same ▸ first)
    exact verdict.trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a input).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a input).2.mpr ha⟩⟩

#print axioms compiled_edge_mass
#print axioms compiled_score_bound
#print axioms reachable_sums_exact
#print axioms decide_sums_exact
#print axioms query_exact
#print axioms compiled_total
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Scaled
