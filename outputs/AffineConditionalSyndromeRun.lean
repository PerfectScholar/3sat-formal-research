import AffineConditionalSyndromeSpan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-! Process independent option blocks, discarding states that no suffix span can finish. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome

open Cslib Cslib.BitString

abbrev Word (m : Nat) := BitString m

def choices (m : Nat) : Blocks → Set (Word m)
  | [] => {0}
  | block :: rest => {z | ∃ x ∈ block, ∃ y ∈ choices m rest, ofList m x + y = z}

theorem choices_span {m : Nat} {blocks : Blocks} {z : Word m} (chosen : z ∈ choices m blocks) :
    z ∈ span m blocks.flatten := by
  induction blocks generalizing z with
  | nil =>
    have zero : z = 0 := chosen
    rw [zero]
    exact (span m []).zero_mem
  | cons block rest ih =>
    obtain ⟨x,hx,y,hy,rfl⟩ := chosen
    apply (span m (block :: rest).flatten).add_mem
    · exact own_span m (by simp [hx])
    · exact span_mono m (fun v hv => List.mem_append_right _ hv) (ih hy)

def combine (m : Nat) (states block : Options) : Options :=
  block.flatMap fun v => states.map fun w => listXor m [w,v]

def advance (target : Bits) (states block : Options) (rest : Blocks) : Options :=
  ((combine target.length states block).eraseDupsBy (fun x y => decide (x = y))).filter
    fun s => inSpan rest.flatten (listXor target.length [s,target])

theorem advance_spec {target z : Bits} {states block : Options} {rest : Blocks} :
    z ∈ advance target states block rest ↔
      (∃ v ∈ block, ∃ w ∈ states, listXor target.length [w,v] = z) ∧
        ofList target.length z + ofList target.length target ∈ span target.length rest.flatten := by
  simp only [advance,List.mem_filter,List.mem_eraseDupsBy_eq,combine,List.mem_flatMap,List.mem_map]
  apply and_congr_right
  intro _
  rw [inSpan_exact,length_listXor,ofList_listXor_pair]

theorem advance_width {target z : Bits} {states block : Options} {rest : Blocks}
    (used : z ∈ advance target states block rest) : z.length = target.length := by
  obtain ⟨⟨_,_,_,_,rfl⟩,_⟩ := advance_spec.mp used
  exact length_listXor ..

theorem advance_nodup (target : Bits) (states block : Options) (rest : Blocks) :
    (advance target states block rest).Nodup := by
  unfold advance
  exact (List.nodup_eraseDupsBy_eq _).filter _

def Feasible (target : Bits) (states : Options) (remaining : Blocks) : Prop :=
  ∃ w ∈ states, ∃ z ∈ choices target.length remaining,
    ofList target.length w + z = ofList target.length target

private theorem add_cancel_self (m : Nat) (a : Word m) : a + a = 0 := by
  funext i
  change a i + a i = (0 : Bool)
  cases a i <;> rfl

theorem advance_exact (target : Bits) (states block : Options) (rest : Blocks) :
    Feasible target (advance target states block rest) rest ↔ Feasible target states (block::rest) := by
  constructor
  · rintro ⟨combined,used,y,hy,total⟩
    obtain ⟨⟨v,hv,w,hw,rfl⟩,_⟩ := advance_spec.mp used
    refine ⟨w,hw,ofList target.length v + y,⟨v,hv,y,hy,rfl⟩,?_⟩
    simpa only [ofList_listXor_pair,add_assoc] using total
  · rintro ⟨w,hw,suffix,⟨v,hv,y,hy,rfl⟩,total⟩
    let s := listXor target.length [w,v]
    have solved : ofList target.length s + y = ofList target.length target := by
      simpa only [s,ofList_listXor_pair,add_assoc] using total
    have stillPossible : ofList target.length s + ofList target.length target = y := by
      rw [← solved,← add_assoc,add_cancel_self,zero_add]
    have used : s ∈ advance target states block rest :=
      advance_spec.mpr ⟨⟨v,hv,w,hw,rfl⟩,stillPossible ▸ choices_span (z := y) hy⟩
    exact ⟨s,used,y,hy,solved⟩

def limit (cap : Nat) (target : Bits) (states block : Options) (rest : Blocks) : Option Options :=
  let res := advance target states block rest
  if res.length ≤ cap then some res else none

theorem limit_some {cap : Nat} {target : Bits} {states block out : Options} {rest : Blocks}
    (ok : limit cap target states block rest = some out) :
    out = advance target states block rest ∧ out.length ≤ cap := by
  unfold limit at ok
  dsimp only at ok
  split at ok
  · rename_i bound
    cases ok
    exact ⟨rfl,bound⟩
  · contradiction

def runFrom (cap : Nat) (target : Bits) (states : Options) : Blocks → Option Bool
  | [] => some (states.contains target)
  | block::rest => (limit cap target states block rest).bind fun kept => runFrom cap target kept rest

def zeroWord (target : Bits) : Bits := List.replicate target.length false

def run (cap : Nat) (target : Bits) (blocks : Blocks) : Option Bool :=
  runFrom cap target [zeroWord target] blocks

theorem read_zero (target : Bits) : ofList target.length (zeroWord target) = 0 := by
  funext i
  simp [ofList,zeroWord,Bool.zero_eq_false]

theorem runFrom_exact {cap : Nat} {target : Bits} {states : Options} {blocks : Blocks} {b : Bool}
    (well : ∀ w ∈ states, w.length = target.length) (ok : runFrom cap target states blocks = some b) :
    b = true ↔ Feasible target states blocks := by
  induction blocks generalizing states with
  | nil =>
    have bit : states.contains target = b := Option.some.inj ok
    rw [← bit,List.contains_iff_mem]
    constructor
    · intro present
      exact ⟨target,present,0,rfl,add_zero _⟩
    · rintro ⟨w,used,y,hy,eq⟩
      have zero : y = 0 := hy
      rw [zero,add_zero] at eq
      have original : w = target := by
        calc
          w = List.ofFn (ofList target.length w) := (ofFn_ofList (well w used)).symm
          _ = List.ofFn (ofList target.length target) := congrArg List.ofFn eq
          _ = target := ofFn_ofList rfl
      exact original ▸ used
  | cons block tail ih =>
    cases h : limit cap target states block tail with
    | none => simp [runFrom,h] at ok
    | some next =>
      have result : runFrom cap target next tail = some b := by simpa [runFrom,h] using ok
      have statesEq := (limit_some h).1
      subst next
      exact (ih (fun _ => advance_width) result).trans (advance_exact ..)

theorem run_exact {cap : Nat} {target : Bits} {blocks : Blocks} {b : Bool}
    (ok : run cap target blocks = some b) :
    b = true ↔ ofList target.length target ∈ choices target.length blocks := by
  rw [runFrom_exact (states := [zeroWord target]) (by simp [zeroWord]) ok]
  simp only [Feasible,List.mem_singleton,exists_eq_left,read_zero,zero_add]
  exact ⟨fun ⟨z,h,he⟩ => he ▸ h,fun yes => ⟨_,yes,rfl⟩⟩

end BooleanWitnessAlgebra.Conditional.Syndrome
