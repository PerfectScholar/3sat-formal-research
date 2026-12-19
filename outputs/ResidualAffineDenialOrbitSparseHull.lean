import ResidualAffineDenialOrbitPairHull
import ResidualAffineDenialOrbitAffineComplementPotential

/-! An upper bound strictly below half the starting affine region rules out
any new affine consequence. Overlap between the explicit banks only lowers
the union mass. Unreachable words may safely be counted in the upper bound. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Bits Covered worlds extend mem_worlds restrict_world)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open DenialRank (covered_prepend)
open PairHalf (holds_cons)
open PeriodQuotient (Good)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins pins)

set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

abbrev Input := Equations × List Table

def charge (cap : Nat) (F : Equations) (t : Table) : Nat :=
  t.2.length * TwoKernels.weight cap F t.1

def total (cap : Nat) (p : Input) : Nat := (p.2.map (charge cap p.1)).sum

def light (cap : Nat) (p : Input) : Bool := decide (2 * total cap p < 2^cap)

def Models (p : Input) (a : Assignment) : Prop :=
  p.1.Holds a ∧ ∀ t ∈ p.2, signature t.1 a ∉ t.2

private theorem mem_events {s : Finset Nat} {F : Equations} {t : Table} {a : Bits s} :
    a ∈ TwoKernels.events s F t ↔ a ∈ worlds s F ∧ signature t.1 (extend s a) ∈ t.2 := by
  change a ∈ (worlds s F).filter (fun w => signature t.1 (extend s w) ∈ t.2.toFinset) ↔ _
  simp

theorem bank_bound {s : Finset Nat} {F : Equations} {t : Table} {cap : Nat}
    (base : Covered s F) (chart : Covered s t.1) (width : t.1.length ≤ cap)
    (live : XORSAT.Satisfiable F) (good : Good t) :
    2^cap * (TwoKernels.events s F t).card ≤ charge cap F t * (worlds s F).card := by
  let fiber := Feedback.bare F
  let reachable := CollectiveCover.restrict fiber t
  have empty : fiber.2.length = fiber.1.2.length := rfl
  have baseEq : CollectiveCover.conditioned fiber = F := PairHull.bare_conditioned _
  have liveFiber : XORSAT.Satisfiable (CollectiveCover.conditioned fiber) := baseEq ▸ live
  have reachableChart : reachable.1 = t.1 := rfl
  have subset : reachable.2.Sublist t.2 := by
    change (CollectiveCover.restrict fiber t).2.Sublist t.2
    rw [CollectiveCover.word_filter]
    exact List.filter_sublist
  have fit (w : Word) (hw : w ∈ reachable.2) :
      w.length = reachable.1.length ∧ XORSAT.Satisfiable (TwoKernels.leftRegion F reachable.1 w) := by
    obtain ⟨used,consistent⟩ := (CollectiveCover.mem_restrict empty liveFiber good.2).mp hw
    exact ⟨good.2 w used,by rwa [baseEq] at consistent⟩
  have same : TwoKernels.events s F t = TwoKernels.events s F reachable := by
    ext a
    simp only [mem_events]
    apply and_congr_right
    intro inBase
    have on : (CollectiveCover.conditioned fiber).Holds (extend s a) := by
      rw [baseEq]
      exact mem_worlds.mp inBase
    rw [reachableChart]
    exact (CollectiveCover.restricted_event on empty good.2).symm
  rw [same,TwoKernels.bank_mass base (t := reachable) (reachableChart.symm ▸ chart)
    (reachableChart.symm ▸ width) (subset.nodup good.1) fit,reachableChart,charge]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ subset.length_le)

private noncomputable def coveredWorlds (s : Finset Nat) (F : Equations) : List Table → Finset (Bits s)
  | [] => ∅
  | t::ts => TwoKernels.events s F t ∪ coveredWorlds s F ts

private theorem mem_coveredWorlds {s : Finset Nat} {F : Equations} {ts : List Table} {a : Bits s} :
    a ∈ coveredWorlds s F ts ↔ ∃ t ∈ ts, a ∈ TwoKernels.events s F t := by
  induction ts with
  | nil => simp [coveredWorlds]
  | cons t ts ih => simp only [coveredWorlds,Finset.mem_union,ih,List.mem_cons]; aesop

private theorem union_bound {s : Finset Nat} {F : Equations} {ts : List Table} {cap : Nat}
    (base : Covered s F) (live : XORSAT.Satisfiable F)
    (shape : ∀ t ∈ ts, Good t ∧ Covered s t.1 ∧ t.1.length ≤ cap) :
    2^cap * (coveredWorlds s F ts).card ≤ total cap (F,ts) * (worlds s F).card := by
  induction ts with
  | nil => simp [coveredWorlds,total]
  | cons t ts ih =>
    obtain ⟨good,chart,width⟩ := shape t List.mem_cons_self
    have head := bank_bound base chart width live good
    have tail := ih (fun u hu => shape u (List.mem_cons_of_mem _ hu))
    calc
      _ ≤ 2^cap * ((TwoKernels.events s F t).card + (coveredWorlds s F ts).card) :=
        Nat.mul_le_mul_left _ (Finset.card_union_le ..)
      _ ≤ (charge cap F t + total cap (F,ts)) * (worlds s F).card := by
        rw [Nat.mul_add,Nat.add_mul]
        exact Nat.add_le_add head tail
      _ = _ := rfl

private theorem violation_half {s : Finset Nat} {F : Equations} {e : Eqn}
    (base : Covered s F) (scope : ∀ v ∈ e.vars, v ∈ s)
    (live : XORSAT.Satisfiable (AffineWidthTwo.negate e :: F)) :
    (worlds s F).card ≤ 2 * (worlds s (AffineWidthTwo.negate e :: F)).card := by
  have names : Covered s [AffineWidthTwo.negate e] := by simpa [Covered,AffineWidthTwo.negate] using scope
  have yes := (XORSAT.solve_eq_true_iff _).mpr live
  have mass := SmallCoverage.mass_exact (budget := 1) base names (by simp)
  have power : 0 < SmallCoverage.scale 1 (AffineRelativeBasis.select F [AffineWidthTwo.negate e]).length :=
    Nat.pow_pos (by decide)
  change SmallCoverage.mass 1 (F,[AffineWidthTwo.negate e]) * _ = _ at mass
  simp only [SmallCoverage.mass,List.singleton_append,yes,ite_true,Nat.pow_one] at mass
  exact (Nat.le_mul_of_pos_left _ power).trans_eq mass

theorem no_new_equation {p : Input} {e : Eqn} {cap : Nat}
    (good : ∀ t ∈ p.2, Good t ∧ t.1.length ≤ cap) (sparse : light cap p = true)
    (forced : ∀ a, Models p a → e.Holds a) :
    ∀ a, p.1.Holds a → e.Holds a := by
  classical
  let s := (XORSAT.labels (e :: p.1 ++ p.2.flatMap Prod.fst)).toFinset
  have names (v : Nat) (h : ∃ r ∈ e :: p.1 ++ p.2.flatMap Prod.fst, v ∈ r.vars) : v ∈ s :=
    List.mem_toFinset.mpr (XORSAT.mem_labels.mpr h)
  have eScope : ∀ v ∈ e.vars, v ∈ s := fun v hv => names v ⟨e,List.mem_cons_self,hv⟩
  have base : Covered s p.1 := fun r hr v hv =>
    names v ⟨r,List.mem_cons_of_mem _ (List.mem_append_left _ hr),hv⟩
  have shapes (t : Table) (ht : t ∈ p.2) : Good t ∧ Covered s t.1 ∧ t.1.length ≤ cap :=
    ⟨(good t ht).1,fun r hr v hv => names v
      ⟨r,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,hr⟩)),hv⟩,(good t ht).2⟩
  intro a on
  by_contra fails
  have live : XORSAT.Satisfiable p.1 := ⟨a,on⟩
  let opposite := AffineWidthTwo.negate e
  have opposing : XORSAT.Satisfiable (opposite :: p.1) :=
    ⟨a,(holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr fails,on⟩⟩
  have half := violation_half (e := e) base eScope opposing
  have sub : worlds s (opposite :: p.1) ⊆ coveredWorlds s p.1 p.2 := by
    intro b hb
    have both := (holds_cons ..).mp (mem_worlds.mp hb)
    apply mem_coveredWorlds.mpr
    by_contra absent
    apply (AffineWidthTwo.negate_exact ..).mp both.1
    exact forced _ ⟨both.2,fun t ht hit => absent ⟨t,ht,mem_events.mpr ⟨mem_worlds.mpr both.2,hit⟩⟩⟩
  have upper := union_bound base live shapes
  have positive := Finset.card_pos.mpr ⟨(fun v : ↥s => a v),restrict_world base on⟩
  have slope : 2 * total cap p < 2^cap := of_decide_eq_true sparse
  have impossible := calc
    2^cap * (worlds s p.1).card
      ≤ 2^cap * (2 * (worlds s (opposite :: p.1)).card) := Nat.mul_le_mul_left _ half
    _ ≤ 2 * (2^cap * (coveredWorlds s p.1 p.2).card) := by
      rw [← Nat.mul_assoc,Nat.mul_comm (2^cap) 2,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.card_le_card sub))
    _ ≤ (2 * total cap p) * (worlds s p.1).card := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ upper
    _ < 2^cap * (worlds s p.1).card := Nat.mul_lt_mul_of_pos_right slope positive
  exact (Nat.lt_irrefl _) impossible

theorem sparse_exact {p : Input} {cap : Nat}
    (good : ∀ t ∈ p.2, Good t ∧ t.1.length ≤ cap) (sparse : light cap p = true) (G : Equations) :
    (∀ a, Models p a → G.Holds a) ↔ ∀ a, p.1.Holds a → G.Holds a := by
  constructor
  · intro forced a on e he
    exact no_new_equation good sparse (fun w hw => forced w hw e he) a on
  · exact fun h a ha => h a ha.1

theorem sparse_survives {p : Input} {cap : Nat}
    (good : ∀ t ∈ p.2, Good t ∧ t.1.length ≤ cap) (sparse : light cap p = true)
    (live : XORSAT.Satisfiable p.1) : ∃ a, Models p a := by
  by_contra empty
  obtain ⟨a,ha⟩ := live
  have impossible := no_new_equation (e := ⟨[],true⟩) good sparse
    (fun w model => (empty ⟨w,model⟩).elim) a ha
  exact Bool.false_ne_true impossible

def pairCap (p : PairHull.Input) : Nat := p.2.1.1.length + p.2.2.1.length

def pairData (p : PairHull.Input) : Input := (p.1,[p.2.1,p.2.2])

def decidePair (p : PairHull.Input) : Bool :=
  if light (pairCap p) (pairData p) then XORSAT.solve p.1 else PairHull.decidePair p

private theorem pairModels (p : PairHull.Input) (a : Assignment) :
    Models (pairData p) a ↔ PairHull.Models p a := by
  simp [Models,pairData,PairHull.Models]

theorem decidePair_exact {p : PairHull.Input} (good : PairHull.GoodInput p) :
    decidePair p = true ↔ ∃ a, PairHull.Models p a := by
  unfold decidePair
  split
  · rename_i sparse
    have shape (t : Table) (ht : t ∈ (pairData p).2) : Good t ∧ t.1.length ≤ pairCap p := by
      simp [pairData] at ht
      rcases ht with rfl | rfl
      · exact ⟨good.1,Nat.le_add_right ..⟩
      · exact ⟨good.2,Nat.le_add_left ..⟩
    rw [XORSAT.solve_eq_true_iff]
    constructor
    · intro live
      obtain ⟨a,ha⟩ := sparse_survives shape sparse live
      exact ⟨a,(pairModels ..).mp ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,ha.1⟩
  · exact PairHull.decidePair_exact good

def ask (p : PairHull.Input) (extra : Equations) (ps : Pins) : Bool :=
  decidePair (extra ++ (pins ps ++ p.1),p.2)

theorem ask_eq {p : PairHull.Input} (good : PairHull.GoodInput p) : ask p = PairHull.ask p := by
  funext extra ps
  let fixed : PairHull.Input := (extra ++ (pins ps ++ p.1),p.2)
  exact Bool.eq_iff_iff.mpr
    ((decidePair_exact (p := fixed) good).trans (PairHull.decidePair_exact (p := fixed) good).symm)

def hull (p : PairHull.Request) : Equations := AffineOracleHull.hull (ask p.1) p.2

theorem hull_eq {p : PairHull.Request} (good : PairHull.GoodInput p.1) : hull p = PairHull.hull p := by
  rw [hull,PairHull.hull,ask_eq good]

#print axioms bank_bound
#print axioms no_new_equation
#print axioms sparse_exact
#print axioms decidePair_exact
#print axioms hull_eq

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.SparseHull
