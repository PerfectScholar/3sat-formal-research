import ResidualScopeGuardStarLinearBarrier
import ResidualScopeGuardImplicationTableNative
import ResidualHornPairDepthOneSaturation

/-! Reuse a binary implication table across all long rows in one cofactor. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits

open Cslib.Logic.PL Cslib.Complexity
open GuardImplicationTable (Oracle build precedes)
open GuardAnchorOrder (Precedes)
open ParityReach (Edge)

abbrev base (f : CNF Nat) : CNF Nat := (LocalBinary.start f).1

def targets (o : Oracle) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => r.all fun k => precedes o k l

def compressRow (o : Oracle) (r : Clause Nat) : CNF Nat :=
  if LocalBinary.isBinary r then [r] else (targets o r).map fun l => [l]

def compress (f : CNF Nat) : CNF Nat :=
  let o := build (base f)
  f.flatMap (compressRow o)

def pooled (f : CNF Nat) : CNF Nat := compress (f ++ compress f)

def refute (f : CNF Nat) : Bool := !TwoSAT.solve (pooled f)

theorem base_binary (f : CNF Nat) : LocalBinary.Binary (base f) :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

theorem base_subset (f : CNF Nat) : base f ⊆ f :=
  fun _ hr => (List.mem_filter.mp hr).1

theorem targets_iff {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ targets (build (base f)) r ↔ l ∈ r ∧ ∀ k ∈ r, Precedes (base f) k l := by
  simp only [targets,List.mem_filter,List.all_eq_true,
    GuardImplicationTable.precedes_exact (base_binary f)]

theorem compress_binary (f : CNF Nat) : LocalBinary.Binary (compress f) := by
  intro q hq
  obtain ⟨r,_,used⟩ := List.mem_flatMap.mp hq
  unfold compressRow at used
  split at used
  · rename_i small
    obtain rfl := List.mem_singleton.mp used
    exact of_decide_eq_true small
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    simp

theorem compress_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (compress f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q hq
  obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hq
  have good := (CNF.eval_eq_true_iff ..).mp model r hr
  unfold compressRow at used
  split at used
  · obtain rfl := List.mem_singleton.mp used
    exact good
  · obtain ⟨l,hit,rfl⟩ := List.mem_map.mp used
    obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
    have frame := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp model c (base_subset f hc)
    have chosen := (targets_iff.mp hit).2 k hk a frame (beq_iff_eq.mpr yes)
    simpa [Clause.eval_cons] using chosen

theorem compress_exact_if_covered {f : CNF Nat}
    (covered : ∀ r ∈ f, 2 < r.length → targets (build (base f)) r ≠ [])
    (a : Nat → Bool) : (compress f).eval a = true ↔ f.eval a = true := by
  refine ⟨?_,compress_model⟩
  intro model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_cases small : r.length ≤ 2
  · exact (CNF.eval_eq_true_iff ..).mp model r
      (List.mem_flatMap.mpr ⟨r,hr,by simp [compressRow,LocalBinary.isBinary,small]⟩)
  · have big := Nat.lt_of_not_ge small
    obtain ⟨l,ls,found⟩ := List.exists_cons_of_ne_nil (covered r hr big)
    have hit : l ∈ targets (build (base f)) r := by rw [found]; exact List.mem_cons_self
    have unitRow : [l] ∈ compress f :=
      List.mem_flatMap.mpr ⟨r,hr,by
        simpa [compressRow,LocalBinary.isBinary,small] using
          (List.mem_map_of_mem (f := fun x => [x]) hit)⟩
    have yes := (CNF.eval_eq_true_iff ..).mp model [l] unitRow
    apply (Clause.eval_eq_true_iff ..).mpr
    exact ⟨l,(targets_iff.mp hit).1,beq_iff_eq.mp (by simpa [Clause.eval_cons] using yes)⟩

theorem refute_iff (f : CNF Nat) : refute f = true ↔ ¬ (pooled f).Satisfiable := by
  have exact_ := (TwoSAT.solve_eq_true_iff (pooled f)).trans
    (and_iff_right (compress_binary (f ++ compress f)))
  cases test : TwoSAT.solve (pooled f) <;> simp_all [refute]

theorem refute_sound {f : CNF Nat} (hit : refute f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  have both : (f ++ compress f : CNF Nat).eval a = true := by
    simp [CNF.eval_append,model,compress_model model]
  exact (refute_iff f).mp hit ⟨a,compress_model both⟩

theorem compress_mono {f g : CNF Nat} (sub : f ⊆ g) : compress f ⊆ compress g := by
  intro q hq
  obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hq
  refine List.mem_flatMap.mpr ⟨r,sub hr,?_⟩
  by_cases small : r.length ≤ 2
  · simpa [compressRow,LocalBinary.isBinary,small] using used
  · simp only [compressRow,LocalBinary.isBinary,small,decide_false] at used ⊢
    obtain ⟨l,hit,rfl⟩ := List.mem_map.mp used
    obtain ⟨inside,dominates⟩ := targets_iff.mp hit
    apply List.mem_map_of_mem
    apply targets_iff.mpr
    refine ⟨inside,fun k hk a model good => dominates k hk a ?_ good⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨inF,short⟩ := List.mem_filter.mp hc
    exact (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mpr ⟨sub inF,short⟩)

theorem refute_mono {f g : CNF Nat} (sub : f ⊆ g) (hit : refute f = true) : refute g = true := by
  have expanded : (f ++ compress f : CNF Nat) ⊆ g ++ compress g := by
    intro r hr
    exact List.mem_append.mpr ((List.mem_append.mp hr).imp (sub ·) (compress_mono sub ·))
  apply (refute_iff g).mpr
  rintro ⟨a,model⟩
  apply (refute_iff f).mp hit
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (compress_mono expanded hr)⟩

def detects (f : CNF Nat) (e : Edge) : Bool :=
  refute (HornPair.badPhase f e false) && refute (HornPair.badPhase f e true)

def edges (f : CNF Nat) : List Edge := (HornPair.pairs f.distinctVars).filter (detects f)

theorem detects_sound {f : CNF Nat} {e : Edge} (hit : detects f e = true)
    {a : Nat → Bool} (model : f.eval a = true) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  apply HornPair.sound_of_refuted_phases _ model
  intro bit
  cases bit
  · exact refute_sound (Bool.and_eq_true_iff.mp hit).1
  · exact refute_sound (Bool.and_eq_true_iff.mp hit).2

theorem edges_sound : HornPair.ExtractionSound edges :=
  fun _ _ model _ he => detects_sound (List.mem_filter.mp he).2 model

theorem edges_live : HornPair.ExtractionLive edges := by
  intro f e hit
  have items := (HornPair.pair_iff ..).mp (List.mem_filter.mp hit).1
  exact ⟨CNF.mem_distinctVars.mp items.1,CNF.mem_distinctVars.mp items.2.1,items.2.2⟩

def contract (f : CNF Nat) : CNF Nat := HornPair.runWith edges f

theorem contract_exact (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable :=
  HornPair.runWith_sat edges_sound f

def solve (f : CNF Nat) : Option Bool :=
  if refute f then some false else
  match StarConsequences.solve f with
  | some answer => some answer
  | none => StarConsequences.solve (contract f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases h : refute f = true
  · simp [solve,h] at hit
    subst b
    simpa using refute_sound h
  · cases before : StarConsequences.solve f with
    | none =>
      have after : StarConsequences.solve (contract f) = some b := by simpa [solve,h,before] using hit
      exact (StarConsequences.solve_exact after).trans (contract_exact f)
    | some answer =>
      have eq : answer = b := by simpa [solve,h,before] using hit
      subst b
      exact StarConsequences.solve_exact before

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits
