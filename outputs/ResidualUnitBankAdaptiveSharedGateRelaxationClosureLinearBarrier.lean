import ResidualUnitBankAdaptiveSharedGateRelaxationClosureRun
import ResidualLinearTwoPinBinaryFrame

/-! Linear ternary formulas never add a clause to the closed binary background.
Failure of the ordinary private witness bank can therefore be certified locally. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier

open Cslib.Logic.PL Cslib.Complexity
open BinaryTorsoPath.TwoCut (Pins Bits Query regions valueAt value_tabulate)
open SharedDenials (restrictAt)
open TwoTerminal (Names specification localRows bits_complete)
open BinaryRelaxation (Record records)

set_option maxHeartbeats 650000

theorem linear_subset {f g : CNF Nat} (shape : HornPair.LinearThree f) (sub : g ⊆ f) :
    HornPair.LinearThree g :=
  ⟨fun _ h => shape.1 _ (sub h),fun _ hr _ hs ne => shape.2 _ (sub hr) _ (sub hs) ne⟩

theorem short_pinned_sat {f g : CNF Nat} (shape : HornPair.LinearThree f)
    (p : Pins) (b : Bits) (sub : g ⊆ restrictAt (f,p) b) (small : ∀ c ∈ g,c.length ≤ 2) :
    g.Satisfiable :=
  LinearTwoPinMinimum.BinaryFrame.short_subset_sat shape p.1 p.2 b.1 b.2 sub small

theorem local_no_refutation {f : CNF Nat} (shape : HornPair.LinearThree f) (p : Pins) (s : Names) (b : Bits) :
    BinaryCells.outcome (specification f p s b.1 b.2) ≠ some false := by
  let g := localRows f s
  let r := restrictAt (g,p) b
  have localShape : HornPair.LinearThree g := linear_subset shape (fun _ h => (TwoTerminal.mem_local.mp h).1)
  have probe : Probe.scan 0 r = false := HornPair.scans_two_pins_false localShape p.1 p.2 b.1 b.2
  change BinaryCells.outcome r ≠ some false
  by_cases width : BinaryCells.binary r = true
  · have small := (BinaryCells.binary_iff r).mp width
    have model := short_pinned_sat localShape p b (fun _ hc => hc) small
    have sat : TwoSAT.solve r = true := (TwoSAT.solve_eq_true_iff r).mpr ⟨small,model⟩
    simp [BinaryCells.binary_outcome width,sat]
  · simp [BinaryCells.outcome,width,probe]

theorem reply_keeps_all {f : CNF Nat} (shape : HornPair.LinearThree f) (p : Pins) (b : Bits) :
    BinaryRelaxation.reply (f,p) b ≠ some false := by
  intro rejected
  have yes := short_pinned_sat shape p b
    (g := BinaryRelaxation.core (f,p) b) (fun _ h => (List.mem_filter.mp h).1) (BinaryRelaxation.core_width (f,p) b)
  exact (BinaryRelaxation.reply_refutes ..).mp rejected yes

private theorem emit_empty (p : Pins) (profile : BinaryTorsoPath.TwoCut.Profile)
    (all : ∀ b, valueAt b profile ≠ some false) : PairPart.emit p profile = [] := by
  have keep : TwoTerminal.bits.filter (fun b => valueAt b profile == some false) = [] := by
    exact List.filter_eq_nil_iff.mpr (fun b _ => by simp [all b])
  simp [PairPart.emit,keep]

theorem seed_record_empty {f : CNF Nat} (shape : HornPair.LinearThree f) (p : Pins) :
    BinaryCells.learned (BinaryCells.record f p) = [] := by
  apply emit_empty
  intro b no
  obtain ⟨s,_,rejected⟩ := (BinaryCells.denied_iff (f,p) b).mp ((BinaryCells.fused_cell ..).mp no)
  exact local_no_refutation shape p s b rejected

private theorem flatmap_empty {α β : Type} {xs : List α} {g : α → List β}
    (none : ∀ a ∈ xs,g a = []) : xs.flatMap g = [] := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    rw [List.flatMap_cons,none a List.mem_cons_self,ih (fun x h => none x (List.mem_cons_of_mem _ h))]
    rfl

theorem seed_empty {f : CNF Nat} (shape : HornPair.LinearThree f) : (BinaryCells.snapshot f).1 = [] := by
  have small : CrossDenials.smallRows f = [] :=
    List.filter_eq_nil_iff.mpr (fun c hc => by simp [(shape.1 c hc).1])
  have new : (records f).flatMap BinaryCells.learned = [] := by
    apply flatmap_empty
    intro r hr
    obtain ⟨_,eq⟩ := BinaryCells.record_case hr
    rw [eq,seed_record_empty shape]
  change (CrossDenials.smallRows f ++ (records f).flatMap BinaryCells.learned).dedup = []
  rw [small,new]
  rfl

theorem closed_empty {f : CNF Nat} (shape : HornPair.LinearThree f) : (snapshot f).1 = [] := by
  have seed : BinaryCells.snapshot f = ([],records f) := Prod.ext (seed_empty shape) rfl
  have fixed : expand f ([],records f) = ([],records f) := by
    have no : BinaryRelaxation.additions f ([],records f) = [] := by
      unfold BinaryRelaxation.additions
      simp only [List.append_nil]
      apply flatmap_empty
      intro r _
      apply emit_empty
      intro b
      rw [value_tabulate]
      exact reply_keeps_all shape r.1 b
    simp [expand,no]
  rw [snapshot,seed,close,Function.iterate_fixed fixed]

def BankObstruction (f : CNF Nat) : Prop :=
  ∀ (p : Pins),p ∈ CrossDenials.pairs f → ∀ s ∈ regions (f,p),
    (∃ c ∈ specification f p s false false,2 < c.length) ∧
    PairPart.witnesses (specification f p s false false)
      (PairPart.sampleBank (localRows f s) s) = false

theorem pick_none {f : CNF Nat} (shape : HornPair.LinearThree f) (blocked : BankObstruction f) : pick f = none := by
  apply (pick_none_iff f).mpr
  intro r stored
  by_contra nonempty
  obtain ⟨s,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨area,checks⟩ := (BinaryCells.selected_iff stored _ s).mp used
  obtain ⟨⟨c,here,large⟩,noBank⟩ := blocked r.1 (BinaryCells.record_case stored).1 s area
  have openCell : valueAt (false,false) (CrossDenials.mask ((snapshot f).1,r.1)) ≠ some false := by
    rw [closed_empty shape]
    exact (BinaryRelaxation.mask_admits (by simp) (false,false)).mpr ⟨fun _ => false,rfl,rfl,rfl⟩
  have width : BinaryCells.binary (specification f r.1 s false false) ≠ true :=
    fun yes => by have := (BinaryCells.binary_iff _).mp yes c here; omega
  have noUnit := HornPair.scans_two_pins_false (linear_subset shape (g := localRows f s)
    (fun _ hc => (TwoTerminal.mem_local.mp hc).1)) r.1.1 r.1.2 false false
  have unknown : BinaryCells.outcome (specification f r.1 s false false) = none := by
    change Probe.scan 0 (specification f r.1 s false false) = false at noUnit
    simp [BinaryCells.outcome,width,noUnit]
  have answer := List.all_eq_true.mp checks (false,false) (bits_complete _ _)
  change (if valueAt (false,false) (CrossDenials.mask ((snapshot f).1,r.1)) == some false then true
    else if valueAt (false,false) (BinaryCells.screen (SharedDenials.prepareEntry (f,r.1) s)).2 == some true
      then true else _) = true at answer
  have noWitness : PairPart.witnesses (SharedDenials.read (SharedDenials.prepareEntry (f,r.1) s).2.2 (false,false))
      (PairPart.sampleBank (SharedDenials.prepareEntry (f,r.1) s).2.1 (SharedDenials.prepareEntry (f,r.1) s).1) =
      false := by
    rw [SharedDenials.read_entry]
    exact noBank
  rw [BinaryCells.screen_cell,SharedDenials.read_entry,unknown] at answer
  simp only [beq_iff_eq,openCell,ite_false,reduceCtorEq] at answer
  exact Bool.false_ne_true (noWitness.symm.trans answer)

theorem step_fixed {f : CNF Nat} (shape : HornPair.LinearThree f) (blocked : BankObstruction f) : step f = f :=
  (step_fixed_iff (fun c hc => (shape.1 c hc).1.le)).mpr (pick_none shape blocked)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier
