import ResidualUnitBankAdaptiveSharedGateNeutralPartNative
import ResidualBinaryTorsoTwoCutNative

/-! Classify two-boundary components with checked private assignments and
unit refutations. Grow the private model bank once for all four cells. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows specification bits bits_complete forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile regions tabulate valueAt value_tabulate)

set_option maxHeartbeats 1650000

abbrev Sample := Nat × Names
abbrev Samples := List Sample
abbrev Work := (CNF Nat × Pins) × Samples

def sampleBank (rows : CNF Nat) (s : Names) : Samples :=
  s.map fun seed => (seed,NeutralPart.neighbors rows seed)

def witnesses (rows : CNF Nat) (bank : Samples) : Bool :=
  bank.any fun sample => rows.eval (NeutralPart.privateBit sample.2 sample.1)

def classify (rows : CNF Nat) (bank : Samples) : Option Bool :=
  if witnesses rows bank then some true
  else if Probe.scan 0 rows then some false else none

theorem witnesses_sat {f : CNF Nat} {bank : Samples} (yes : witnesses f bank = true) : f.Satisfiable := by
  obtain ⟨seed,_,model⟩ := List.any_eq_true.mp yes
  exact ⟨NeutralPart.privateBit seed.2 seed.1,model⟩

theorem classify_exact {f : CNF Nat} {bank : Samples} {b : Bool} (result : classify f bank = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases yes : witnesses f bank = true
  · have bit : true = b := by simpa [classify,yes] using result
    exact ⟨fun _ => witnesses_sat yes,fun _ => bit.symm⟩
  · by_cases no : Probe.scan 0 f = true
    · have bit : false = b := by simpa [classify,yes,no] using result
      exact ⟨fun eq => (Bool.false_ne_true (bit.trans eq)).elim,fun sat => (Probe.scan_sound no sat).elim⟩
    · simp [classify,yes,no] at result

theorem classify_of_model {f : CNF Nat} {bank : Samples} {sample : Sample} (present : sample ∈ bank)
    (model : f.eval (NeutralPart.privateBit sample.2 sample.1) = true) : classify f bank = some true := by
  have found : witnesses f bank = true := List.any_eq_true.mpr ⟨sample,present,model⟩
  simp [classify,found]

theorem classify_of_refutation {f : CNF Nat} (bank : Samples) (no : Probe.scan 0 f = true) :
    classify f bank = some false := by
  have absent : witnesses f bank ≠ true := fun yes => Probe.scan_sound no (witnesses_sat yes)
  simp [classify,absent,no]

def cell (w : Work) (b : Bits) : Option Bool :=
  classify ((w.1.1.restrict w.1.2.1 b.1).restrict w.1.2.2 b.2) w.2

def collect (q : Query) (s : Names) : Work :=
  let rows := localRows q.1 s
  ((rows,q.2),sampleBank rows s)

def profile (q : Query) (s : Names) : Profile := tabulate (cell (collect q s))

theorem profile_cell (q : Query) (s : Names) (b : Bits) :
    valueAt b (profile q s) = classify (specification q.1 q.2 s b.1 b.2) (sampleBank (localRows q.1 s) s) := by
  rw [profile,value_tabulate]
  rfl

theorem profile_exact {q : Query} {s : Names} {b : Bits} {reported : Bool}
    (result : valueAt b (profile q s) = some reported) : reported = true ↔
    (specification q.1 q.2 s b.1 b.2).Satisfiable := by
  rw [profile_cell] at result
  exact classify_exact result

def complete (p : Profile) : Bool := bits.all fun b => (valueAt b p).isSome

theorem complete_exact (p : Profile) : complete p = true ↔ ∀ b : Bits, ∃ a : Bool, valueAt b p = some a := by
  constructor
  · intro all ⟨x,y⟩
    have supplied := List.all_eq_true.mp all (x,y) (bits_complete x y)
    generalize h : valueAt (x,y) p = result at supplied
    cases result with
    | none => contradiction
    | some a => exact ⟨a,rfl⟩
  · intro given
    apply List.all_eq_true.mpr
    intro b _
    obtain ⟨a,hit⟩ := given b
    simp [hit]

def emit (border : Pins) (p : Profile) : CNF Nat :=
  (bits.filter fun b => valueAt b p == some false).map (forbidden border)

private theorem forbidden_false_iff (border : Pins) (a : Nat → Bool) (b : Bits) :
    (forbidden border b).eval a = false ↔ b = (a border.1,a border.2) := by
  obtain ⟨x,y⟩ := border
  obtain ⟨lo,hi⟩ := b
  cases lo <;> cases hi <;> cases hx : a x <;> cases hy : a y <;>
    simp [forbidden,Clause.eval_cons,Literal.eval,hx,hy]

theorem emit_eval (border : Pins) (p : Profile) (a : Nat → Bool) :
    (emit border p).eval a = true ↔ valueAt (a border.1,a border.2) p ≠ some false := by
  constructor
  · intro works denied
    have row : forbidden border (a border.1,a border.2) ∈ emit border p :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨bits_complete _ _,beq_iff_eq.mpr denied⟩)
    have no := (forbidden_false_iff border a _).mpr rfl
    exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp works _ row))
  · intro okay
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨b,provided,rfl⟩ := List.mem_map.mp hr
    cases evaluated : (forbidden border b).eval a with
    | true => rfl
    | false =>
      obtain rfl := (forbidden_false_iff border a b).mp evaluated
      exact (okay (beq_iff_eq.mp (List.mem_filter.mp provided).2)).elim

theorem emit_exact {q : Query} {s : Names} (ready : complete (profile q s) = true) (a : Nat → Bool) :
    (emit q.2 (profile q s)).eval a = true ↔ (specification q.1 q.2 s (a q.2.1) (a q.2.2)).Satisfiable := by
  obtain ⟨b,answered⟩ := (complete_exact _).mp ready (a q.2.1,a q.2.2)
  rw [emit_eval,answered,← profile_exact answered]
  cases b <;> decide

theorem emit_count (border : Pins) (p : Profile) : (emit border p).length ≤ 4 := by
  simpa only [emit,List.length_map,show bits.length = 4 by decide] using
    (List.length_filter_le (l := bits) (fun b => valueAt b p == some false))

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart
