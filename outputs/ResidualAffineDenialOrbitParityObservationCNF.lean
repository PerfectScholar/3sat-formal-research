
import ResidualAffineDenialOrbitParityObservation
import PolarityRejectionParityCNF
import ResidualAffineCoverLeafSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ParityObservation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)
open AffineClauseVolume (worlds extend mem_worlds restrict_world Covered)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
attribute [local simp] Bool.zero_eq_false

@[local simp] private theorem addFalse (b : Bool) : b + false = b := by cases b <;> rfl

def oneParity (n : Nat) : Bool := prefixParity (fun _ => true) n

def planes : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)]

theorem plane_mem (b c : Bool) : (b,c) ∈ planes := by
  cases b <;> cases c <;> simp [planes]

def denied (n i : Nat) (bc : Bool × Bool) : Equations :=
  [⟨[data i],false⟩,⟨[guardL n],bc.1⟩,⟨[guardR n],bc.2⟩]

def family (n : Nat) : List Equations :=
  (List.range n).flatMap fun i => planes.map (denied n i)

def query (n : Nat) (b : Bool) : Query := (board n b,family n)

def visiblePins (n : Nat) : Equations := (List.range n).map fun i => ⟨[data i],true⟩

def visibleTrue (n : Nat) (a : Assignment) : Prop := ∀ i < n, a (data i) = true

theorem denied_exact (n i : Nat) (bc : Bool × Bool) (a : Assignment) :
    (denied n i bc).Holds a ↔ a (data i) = false ∧ a (guardL n) = bc.1 ∧ a (guardR n) = bc.2 := by
  simp [denied,AffineSystem.Holds,AffineEquation.Holds]

theorem family_exact (n : Nat) (a : Assignment) :
    (∀ d ∈ family n, ¬ d.Holds a) ↔ visibleTrue n a := by
  constructor
  · intro avoid i hi
    by_contra bad
    let bc := (a (guardL n),a (guardR n))
    have used : denied n i bc ∈ family n :=
      List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map_of_mem (plane_mem ..)⟩
    exact avoid _ used ((denied_exact ..).mpr ⟨Bool.eq_false_of_not_eq_true bad,rfl,rfl⟩)
  · intro all d used sat
    obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp used
    obtain ⟨bc,_,rfl⟩ := List.mem_map.mp t
    exact Bool.false_ne_true (((denied_exact ..).mp sat).1.symm.trans (all _ (List.mem_range.mp hi)))

theorem pins_exact (n : Nat) (a : Assignment) : (visiblePins n).Holds a ↔ visibleTrue n a := by
  simp [visiblePins,visibleTrue,AffineSystem.Holds,AffineEquation.Holds]


theorem compress_family (n : Nat) (base : Equations) (rest : List Equations) :
    SAT (base,family n ++ rest) ↔ SAT (visiblePins n ++ base,rest) := by
  apply exists_congr
  intro a
  change (base.Holds a ∧ ∀ d ∈ family n ++ rest, ¬ d.Holds a) ↔
    (visiblePins n ++ base).Holds a ∧ ∀ d ∈ rest, ¬ d.Holds a
  rw [List.forall_mem_append,family_exact,holds_append,pins_exact]
  tauto

theorem symbolic_decision (n : Nat) (b : Bool) :
    XORSAT.solve (visiblePins n ++ board n b) = true ↔ SAT (query n b) := by
  rw [XORSAT.solve_eq_true_iff]
  have compress := compress_family n (board n b) []
  simpa [AffineCoverLeaf.SAT,XORSAT.Satisfiable,query] using compress.symm

theorem sat_iff_parity (n : Nat) (b : Bool) : SAT (query n b) ↔ b = oneParity n := by
  constructor
  · rintro ⟨a,fit,clear⟩
    have pins := (family_exact n a).mp clear
    have same : (List.range n).map (a ∘ data) = (List.range n).map (fun _ => true) :=
      List.map_congr_left fun i hi => pins i (List.mem_range.mp hi)
    exact (terminal_value fit).symm.trans (congrArg List.sum same)
  · rintro rfl
    exact ⟨lift (fun _ => true),lift_holds _ _,(family_exact ..).mpr fun i _ => lift_data _ _⟩

def xorBlock (i : Nat) : CNF Nat := PolarityProjection.xorRows (accum i) (data i) (accum (i+1))

def rawBoard (n : Nat) (b : Bool) : CNF Nat :=
  [[(accum 0,false)],[(accum n,b)]] ++ (List.range n).flatMap xorBlock

def rawDenial (n i : Nat) (bc : Bool × Bool) : Clause Nat :=
  [(data i,true),(guardL n,!bc.1),(guardR n,!bc.2)]

def rawFamily (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i => planes.map (rawDenial n i)

def raw (n : Nat) (b : Bool) : CNF Nat := rawBoard n b ++ rawFamily n

theorem raw_width (n : Nat) (b : Bool) : ∀ c ∈ raw n b, c.length ≤ 3 := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with pins | gates
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at pins
      rcases pins with rfl | rfl <;> simp
    · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp gates
      simp only [xorBlock,PolarityProjection.xorRows,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl | rfl <;> simp
  · obtain ⟨_,_,used⟩ := List.mem_flatMap.mp hc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    simp [rawDenial]

theorem raw_length (n : Nat) (b : Bool) : (raw n b).length = 8*n+2 := by
  simp [raw,rawBoard,rawFamily,xorBlock,PolarityProjection.xorRows,planes,
    List.length_flatMap]
  omega

theorem rawBoard_exact (n : Nat) (b : Bool) (a : Assignment) :
    (rawBoard n b).eval a = true ↔ (board n b).Holds a := by
  rw [rawBoard,CNF.eval_append,Bool.and_eq_true_iff,CNF.eval_flatMap_eq_true_iff,board_exact]
  have sum_xor (u v : Bool) : Bool.xor u v = u+v := by cases u <;> cases v <;> rfl
  simp [xorBlock,PolarityProjection.xorRows_exact,sum_xor,and_assoc,and_left_comm,and_comm]

theorem rawDenial_exact (n i : Nat) (bc : Bool × Bool) (a : Assignment) :
    (rawDenial n i bc).eval a = true ↔ ¬ (denied n i bc).Holds a := by
  obtain ⟨b,c⟩ := bc
  cases hx : a (data i) <;> cases h0 : a (guardL n) <;> cases h1 : a (guardR n) <;>
    cases b <;> cases c <;> simp [rawDenial,denied_exact,Clause.eval_cons,Literal.eval,hx,h0,h1]

theorem raw_exact (n : Nat) (b : Bool) :
    (raw n b).Satisfiable ↔ SAT (query n b) := by
  change (∃ a, (raw n b).eval a = true) ↔ _
  apply exists_congr
  intro a
  rw [raw,CNF.eval_append,Bool.and_eq_true_iff,rawBoard_exact]
  change ((board n b).Holds a ∧ (rawFamily n).eval a = true) ↔
    (board n b).Holds a ∧ ∀ d ∈ family n, ¬ d.Holds a
  apply and_congr_right
  intro _
  simp only [rawFamily,family,CNF.eval_flatMap_eq_true_iff,CNF.eval_map_eq_true_iff,rawDenial_exact,
    List.forall_mem_flatMap,List.forall_mem_map]

theorem no_fixed_order_decider {n k : Nat} (limited : k < n) :
    ¬ ∃ f : (List Test → Nat) → Bool, ∀ b : Bool, f (replies n k b) = true ↔ (raw n b).Satisfiable := by
  rintro ⟨f,correct⟩
  have good : (raw n (oneParity n)).Satisfiable := (raw_exact ..).mpr ((sat_iff_parity ..).mpr rfl)
  have hit := (correct (oneParity n)).mpr good
  rw [replies_equal limited (oneParity n)] at hit
  have wrong := (correct (!(oneParity n))).mp hit
  have same := (sat_iff_parity ..).mp ((raw_exact ..).mp wrong)
  cases h : oneParity n <;> simp [h] at same

theorem board_scope (n : Nat) (b : Bool) : Covered (scope n) (board n b) := by
  intro e he v hv
  rcases List.mem_cons.mp he with rfl | later
  · have ev : v = accum 0 := List.mem_singleton.mp hv
    simp [ev,scope,accum]
  rcases List.mem_append.mp later with inGate | atEnd
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp inGate
    have ib := List.mem_range.mp hi
    simp only [gate,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp only [scope,Finset.mem_range,accum,data] <;> omega
  · have eq : e = terminal n b := List.mem_singleton.mp atEnd
    subst e
    have ev : v = accum n := List.mem_singleton.mp hv
    simp [ev,scope,accum]

def chosenPhase (n : Nat) (a : Assignment) : Prop :=
  a (guardL n) = false ∧ a (guardR n) = false

def testAll (n : Nat) : List Test := (List.range n).map fun i => (i,false,false,false)

theorem testAll_exact (n : Nat) (a : Assignment) :
    agrees n (testAll n) a ↔ ¬ chosenPhase n a ∨ chosenPhase n a ∧ visibleTrue n a := by
  by_cases phase : chosenPhase n a
  · have p := phase
    unfold chosenPhase at p
    simp [agrees,testAll,detects,p.1,p.2,phase,visibleTrue,List.mem_range]
  · have diff : a (guardL n) = true ∨ a (guardR n) = true := by
      cases hL : a (guardL n) <;> cases hR : a (guardR n) <;> simp [chosenPhase,hL,hR] at phase ⊢
    have good : agrees n (testAll n) a := by
      rcases diff with left | right
      · simp [agrees,testAll,detects,left]
      · simp [agrees,testAll,detects,right]
    simp [phase,good]

private theorem count_split (n : Nat) (b : Bool) {p q : Assignment → Prop}
    (opposes : ∀ a, p a → ¬ q a) :
    count n b (fun a => p a ∨ q a) = count n b p + count n b q := by
  classical
  have parts : samples n b (fun a => p a ∨ q a) = samples n b p ∪ samples n b q := by
    ext x
    simp only [mem_samples,Finset.mem_union]
    tauto
  have apart : Disjoint (samples n b p) (samples n b q) := Finset.disjoint_left.mpr fun _ ha hq =>
    opposes _ (mem_samples.mp ha).2 (mem_samples.mp hq).2
  unfold count
  rw [parts,Finset.card_union_of_disjoint apart]

theorem order_n_distinguishes {n : Nat} (hn : 0 < n) :
    replies n n (oneParity n) (testAll n) > replies n n (!(oneParity n)) (testAll n) := by
  classical
  let off (a : Assignment) := ¬ chosenPhase n a
  let on (a : Assignment) := chosenPhase n a ∧ visibleTrue n a
  have exc (a : Assignment) (h : off a) : ¬ on a := fun fit => h fit.1
  have okOff : Observes n ∅ off := by
    intro a b _ left right
    simp only [off,chosenPhase,left,right]
  have same := proper_counts_equal (k := 0) hn (by simp) (oneParity n) okOff
  have form (b : Bool) : replies n n b (testAll n) = count n b off + count n b on := by
    have coincides : agrees n (testAll n) = fun a => off a ∨ on a :=
      funext fun a => propext (testAll_exact n a)
    have bound := List.toFinset_card_le (l := (testAll n).map Prod.fst)
    have len : (visible (testAll n)).card ≤ n := by simpa [visible,testAll] using bound
    simp only [replies,len,ite_true,coincides,count_split n b exc]
  have bad : count n (!(oneParity n)) on = 0 := by
    unfold count
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨fit,_,yes⟩ := mem_samples.mp hx
    have g := (sat_iff_parity ..).mp (show SAT (query n (!(oneParity n))) from
      ⟨_,fit,(family_exact ..).mpr yes⟩)
    cases h : oneParity n <;> simp [h] at g
  have good : 0 < count n (oneParity n) on := by
    unfold count
    apply Finset.card_pos.mpr
    let read (i : Nat) := decide (i < n)
    let a := lift read
    have sameParity : prefixParity read n = oneParity n := by
      unfold prefixParity oneParity
      congr 1
      apply List.map_congr_left
      intro i hi
      exact decide_eq_true (List.mem_range.mp hi)
    have model : (board n (oneParity n)).Holds a := sameParity ▸ lift_holds read n
    let w : AffineClauseVolume.Bits (scope n) := fun v => a v
    have rd {v : Nat} (within : v ∈ scope n) : extend (scope n) w v = a v := by
      simp [extend,w,within]
    have holds := mem_worlds.mp (restrict_world (board_scope n (oneParity n)) model)
    refine ⟨w,mem_samples.mpr ⟨holds,?_⟩⟩
    refine ⟨⟨?_,?_⟩,fun i hi => ?_⟩
    · rw [rd (by simp [guardL,data,scope]; omega)]
      simp [a,guardL,read]
    · rw [rd (by simp [guardR,data,scope]; omega)]
      simp [a,guardR,read]
    · rw [rd (by simp [data,scope]; omega)]
      simp [a,read,hi]
  rw [form,form,← same,bad]
  omega

#print axioms compress_family
#print axioms symbolic_decision
#print axioms raw_width
#print axioms raw_length
#print axioms raw_exact
#print axioms no_fixed_order_decider
#print axioms order_n_distinguishes
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ParityObservation
