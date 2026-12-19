import ResidualCyclicWindowRelativeBinaryArmErasureNative
import ResidualAffinePhaseTransferExactHardness

/-! Repair the targets demanded by the current guard values without listing those values. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineTriangularPivots (xor_board)
open FlipNormalization (xor)

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

abbrev Rows := XORSAT.System

def pin (v : Nat) (b : Bool) : AffineEquation Nat := ⟨[v],b⟩
def tie (u v : Nat) : AffineEquation Nat := ⟨[u,v],false⟩

theorem pin_exact (a : Nat → Bool) (v : Nat) (b : Bool) : (pin v b).Holds a ↔ a v = b := by
  simp [pin,AffineEquation.Holds]

theorem tie_exact (a : Nat → Bool) (u v : Nat) : (tie u v).Holds a ↔ a u = a v := by
  cases hu : a u <;> cases hv : a v <;> simp [tie,AffineEquation.Holds,hu,hv] <;> decide

def crop (ns : List Nat) (d : Nat → Bool) (v : Nat) : Bool :=
  if ns.contains v then d v else false

def kernel (ns : List Nat) (g : Rows) : Rows :=
  g.map (fun e => ⟨e.vars.filter ns.contains,false⟩)

private theorem cropped_sum (ns vs : List Nat) (d : Nat → Bool) :
    ((vs.filter ns.contains).map d).sum = (vs.map (crop ns d)).sum := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    by_cases hv : v ∈ ns
    · simp [crop,hv,ih]
    · simp [crop,hv,ih,Bool.zero_eq_false]

namespace SourceKernel
export PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit (kernel)
export PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness (kernel_xor_exact)
end SourceKernel

theorem kernel_exact (ns : List Nat) (g : Rows) (d : Nat → Bool) :
    (kernel ns g).Holds d ↔ (SourceKernel.kernel g).Holds (crop ns d) := by
  simp only [kernel,SourceKernel.kernel,AffineSystem.Holds,List.forall_mem_map,AffineEquation.Holds,cropped_sum]

def frozen (g : Rows) (v : Nat) : Bool := AffineWidthTwo.implies (g,pin v false)

def linked (g : Rows) (u v : Nat) : Bool := AffineWidthTwo.implies (g,tie u v)

theorem frozen_exact (g : Rows) (v : Nat) : frozen g v = true ↔ ∀ d,g.Holds d → d v = false := by
  simp [frozen,AffineWidthTwo.implies_exact,pin_exact]

theorem linked_exact (g : Rows) (u v : Nat) : linked g u v = true ↔ ∀ d,g.Holds d → d u = d v := by
  simp [linked,AffineWidthTwo.implies_exact,tie_exact]

theorem linked_refl (g : Rows) (v : Nat) : linked g v v = true :=
  (linked_exact g v v).mpr fun _ _ => rfl

theorem linked_swap {g : Rows} {u v : Nat} (h : linked g u v = true) : linked g v u = true :=
  (linked_exact g v u).mpr fun a ha => ((linked_exact g u v).mp h a ha).symm

theorem linked_trans {g : Rows} {u v w : Nat}
    (h : linked g u v = true) (k : linked g v w = true) : linked g u w = true :=
  (linked_exact g u w).mpr fun a ha => ((linked_exact g u v).mp h a ha).trans
    ((linked_exact g v w).mp k a ha)

theorem frozen_transfer {g : Rows} {u v : Nat} (h : linked g u v = true)
    (zero : frozen g u = true) : frozen g v = true :=
  (frozen_exact g v).mpr fun a ha =>
    ((linked_exact g u v).mp h a ha).symm.trans ((frozen_exact g u).mp zero a ha)

def envelope (ns : List Nat) (K : Rows) : Rows :=
  ((ns.filter (frozen K)).map (fun v => pin v false)) ++
    ns.flatMap (fun v => (ns.filter (linked K v)).map (tie v))

theorem envelope_exact (ns : List Nat) (K : Rows) (d : Nat → Bool) :
    (envelope ns K).Holds d ↔
      (∀ v ∈ ns, frozen K v = true → d v = false) ∧
      (∀ u ∈ ns,∀ v ∈ ns, linked K u v = true → d u = d v) := by
  unfold envelope
  rw [AffineRelativeBasis.holds_append]
  simp only [AffineSystem.Holds,List.forall_mem_map,List.forall_mem_flatMap,List.mem_filter,pin_exact,tie_exact,and_imp]

def complete (ns : List Nat) (K : Rows) : Bool :=
  Implication.implies (envelope ns K,K)

theorem complete_exact (ns : List Nat) (K : Rows) :
    complete ns K = true ↔ ∀ d, (envelope ns K).Holds d ↔ K.Holds d := by
  rw [complete,Implication.implies_exact]
  constructor
  · intro checked d
    refine ⟨checked d,fun model => (envelope_exact ns K d).mpr ⟨?_,?_⟩⟩
    · exact fun v _ zero => (frozen_exact K v).mp zero d model
    · exact fun u _ v _ pair => (linked_exact K u v).mp pair d model
  · exact fun h d env => (h d).mp env

def demands (k : Nat) (K : Rows) (a : Nat → Bool) : Prop :=
    (∀ i < k, frozen K (k+i) = true → a i = true → a (k+i) = true) ∧
    (∀ i < k, ∀ j < k, linked K (k+i) (k+j) = true →
      a i = true → a j = true → a (k+i) = a (k+j))

def needed (k : Nat) (K : Rows) (a : Nat → Bool) (v : Nat) : Bool :=
  (List.range k).any fun i => linked K v (k+i) && a i && !a (k+i)

theorem needed_exact (k : Nat) (K : Rows) (a : Nat → Bool) (v : Nat) :
    needed k K a v = true ↔ ∃ i < k,linked K v (k+i) = true ∧ a i = true ∧ a (k+i) = false := by
  simp [needed,List.any_eq_true,Bool.and_eq_true,and_assoc]

private theorem demand_mask {k : Nat} {K : Rows} {a : Nat → Bool} (good : demands k K a) :
    (envelope (targetNames k) K).Holds (needed k K a) := by
  apply (envelope_exact ..).mpr
  constructor
  · intro v _ zero
    apply Bool.eq_false_iff.mpr
    intro neededTrue
    obtain ⟨i,hi,pair,on,off⟩ := (needed_exact ..).mp neededTrue
    exact Bool.false_ne_true (off.symm.trans (good.1 i hi (frozen_transfer pair zero) on))
  · intro u _ v _ same
    apply Bool.eq_iff_iff.mpr
    rw [needed_exact,needed_exact]
    constructor
    · rintro ⟨i,hi,pair,on,off⟩
      exact ⟨i,hi,linked_trans (linked_swap same) pair,on,off⟩
    · rintro ⟨i,hi,pair,on,off⟩
      exact ⟨i,hi,linked_trans same pair,on,off⟩

private theorem read_mask {k : Nat} {K : Rows} {a : Nat → Bool} (good : demands k K a)
    {i : Nat} (hi : i < k) (on : a i = true) :
    needed k K a (k+i) = !a (k+i) := by
  cases bit : a (k+i)
  · exact (needed_exact ..).mpr ⟨i,hi,linked_refl K _,on,bit⟩
  · apply Bool.eq_false_iff.mpr
    intro trueMask
    obtain ⟨j,hj,pair,active,off⟩ := (needed_exact ..).mp trueMask
    exact Bool.false_ne_true (off.symm.trans (((good.2 i hi j hj pair on active).symm).trans bit))

/-- Compatibility tests are necessary for all fibres, and sufficient when the kernel has its alias presentation. -/
theorem fibre_necessary {k : Nat} {g : Rows} {a b : Nat → Bool}
    (ha : g.Holds a) (hb : g.Holds b) (agree : Cofactor.AgreesOutside (targetNames k) b a)
    (ordinary : (board k).eval b = true) : demands k (kernel (targetNames k) g) a := by
  let ns := targetNames k
  let K := kernel ns g
  let d := xor a b
  have cropEq : crop ns d = d := by
    funext v
    by_cases hit : v ∈ ns
    · simp [crop,hit]
    · simp [crop,d,FlipNormalization.xor,hit,agree v hit]
  have valid : K.Holds d :=
    (kernel_exact ns g d).mpr (cropEq.symm ▸ (SourceKernel.kernel_xor_exact ha b).mpr hb)
  have guard (i : Nat) (hi : i < k) : b i = a i :=
    agree i (fun h => by have lo := ((targetNames_exact k i).mp h).1; omega)
  have target (i : Nat) (hi : i < k) (on : a i = true) : b (k+i) = true :=
    (board_exact k b).mp ordinary i hi ((guard i hi).trans on)
  have direction (i : Nat) (hi : i < k) (on : a i = true) : d (k+i) = !a (k+i) := by
    simp [d,FlipNormalization.xor,target i hi on]
  constructor
  · intro i hi zero on
    have h := (frozen_exact K (k+i)).mp zero d valid
    rw [direction i hi on] at h
    cases bit : a (k+i) <;> simp_all
  · intro i hi j hj pair on next
    have h := (linked_exact K (k+i) (k+j)).mp pair d valid
    rw [direction i hi on,direction j hj next] at h
    cases bi : a (k+i) <;> cases bj : a (k+j) <;> simp_all

theorem fibre_sufficient {k : Nat} {g : Rows} {a : Nat → Bool}
    (full : complete (targetNames k) (kernel (targetNames k) g) = true) (model : g.Holds a)
    (good : demands k (kernel (targetNames k) g) a) :
    ∃ b,Cofactor.AgreesOutside (targetNames k) b a ∧ g.Holds b ∧ (board k).eval b = true := by
  let ns := targetNames k
  let K := kernel ns g
  let d := needed k K a
  let b := xor a (crop ns d)
  have valid := (kernel_exact ns g d).mp ((complete_exact ..).mp full d |>.mp (demand_mask good))
  have agrees : Cofactor.AgreesOutside ns b a := fun v off => by simp [b,crop,off,FlipNormalization.xor]
  refine ⟨b,agrees,(SourceKernel.kernel_xor_exact model b).mp ?_,(board_exact k b).mpr ?_⟩
  · have equal : xor a b = crop ns d := by
      funext v
      change (a v ^^ (a v ^^ crop ns d v)) = crop ns d v
      cases a v <;> cases crop ns d v <;> rfl
    exact equal.symm ▸ valid
  · intro i hi on
    have off : i ∉ ns := fun h => by have bounds := (targetNames_exact k i).mp h; omega
    have active := (agrees i off).symm.trans on
    have inside : k+i ∈ ns := (targetNames_exact ..).mpr (by omega)
    change (a (k+i) ^^ crop ns d (k+i)) = true
    unfold crop
    rw [ite_eq_left (List.contains_iff_mem.mpr inside)]
    change (a (k+i) ^^ needed k (kernel (targetNames k) g) a (k+i)) = true
    rw [read_mask good hi active]
    cases a (k+i) <;> rfl

def fixedSafe (g : Rows) (k i : Nat) : Bool :=
  AffineWidthTwo.implies (pin i true :: g,pin (k+i) true)

def pairSafe (g : Rows) (k i j : Nat) : Bool :=
  AffineWidthTwo.implies (pin i true :: pin j true :: g,tie (k+i) (k+j))

theorem fixedSafe_exact (g : Rows) (k i : Nat) :
    fixedSafe g k i = true ↔ ∀ a,g.Holds a → a i = true → a (k+i) = true := by
  simp only [fixedSafe,AffineWidthTwo.implies_exact,AffineSystem.Holds,List.forall_mem_cons,pin_exact,and_imp]
  exact forall_congr' fun a => by tauto

theorem pairSafe_exact (g : Rows) (k i j : Nat) :
    pairSafe g k i j = true ↔ ∀ a,g.Holds a → a i = true → a j = true → a (k+i) = a (k+j) := by
  simp only [pairSafe,AffineWidthTwo.implies_exact,AffineSystem.Holds,List.forall_mem_cons,pin_exact,tie_exact,and_imp]
  exact forall_congr' fun a => by tauto

def ruleSafe (k : Nat) (g : Rows) (e : AffineEquation Nat) : Bool :=
  let i := e.vars.headD 0 - k
  let j := e.vars.getD 1 0 - k
  if e.vars.length = 1 then fixedSafe g k i
  else if e.vars.length = 2 then pairSafe g k i j
  else false

def checkRows (k : Nat) (g checks : Rows) : Bool := checks.all (ruleSafe k g)

def safe (k : Nat) (K g : Rows) : Bool := checkRows k g (envelope (targetNames k) K)

theorem safe_exact (k : Nat) (K g : Rows) :
    safe k K g = true ↔ ∀ a,g.Holds a → demands k K a := by
  have unit (i : Nat) : ruleSafe k g (pin (k+i) false) = fixedSafe g k i := by
    simp [ruleSafe,pin]
  have pair (i j : Nat) : ruleSafe k g (tie (k+i) (k+j)) = pairSafe g k i j := by
    simp [ruleSafe,tie]
  simp only [safe,checkRows,envelope,List.all_append,Bool.and_eq_true,List.all_eq_true,
    List.forall_mem_map,List.forall_mem_flatMap,List.mem_filter,and_imp,targetNames,List.mem_range,
    unit,pair,fixedSafe_exact,pairSafe_exact,demands]
  constructor
  · rintro ⟨units,pairs⟩ a model
    exact ⟨fun i hi z => units i hi z a model,fun i hi j hj z => pairs i hi j hj z a model⟩
  · intro rules
    exact ⟨fun i hi z a model => (rules a model).1 i hi z,fun i hi j hj z a model => (rules a model).2 i hi j hj z⟩

def admitted (k : Nat) (g : Rows) : Bool :=
  let ns := targetNames k
  let K := kernel ns g
  let checks := envelope ns K
  Implication.implies (checks,K) && checkRows k g checks

theorem admitted_split (k : Nat) (g : Rows) :
    admitted k g = (complete (targetNames k) (kernel (targetNames k) g) &&
      safe k (kernel (targetNames k) g) g) := rfl

theorem admission_exact {k : Nat} {g : Rows}
    (full : complete (targetNames k) (kernel (targetNames k) g) = true) :
    admitted k g = true ↔ ∀ a,g.Holds a →
      ∃ b,Cofactor.AgreesOutside (targetNames k) b a ∧ g.Holds b ∧ (board k).eval b = true := by
  simp only [admitted_split,full,Bool.true_and,safe_exact]
  constructor
  · exact fun ok a ha => fibre_sufficient full ha (ok a ha)
  · intro lift a ha
    obtain ⟨b,agree,hb,yes⟩ := lift a ha
    exact fibre_necessary ha hb agree yes

theorem erase_with_exterior {k : Nat} {g : Rows} (ok : admitted k g = true) {f : CNF Nat}
    (outside : ∀ v ∈ f.vars,v ∉ targetNames k) :
    Satisfiable (g,board k ++ f) ↔ Satisfiable (g,f) := by
  constructor
  · rintro ⟨a,rows,ordinary⟩
    have conjunct : ((board k).eval a && f.eval a) = true := by
      simpa only [CNF.eval_append] using ordinary
    exact ⟨a,rows,(Bool.and_eq_true_iff.mp conjunct).2⟩
  · rintro ⟨a,rows,ordinary⟩
    have full := (Bool.and_eq_true_iff.mp ok).1
    obtain ⟨b,agree,hb,yes⟩ := (admission_exact full).mp ok a rows
    have same : f.eval b = f.eval a := CNF.eval_congr (fun v hv => agree v (outside v hv))
    exact ⟨b,hb,by simp [CNF.eval_append,yes,same,ordinary]⟩

def attempt (s : State) : Option Bool :=
  let k := s.2.length
  if s.2 = board k then
    if admitted k s.1 then some (XORSAT.solve s.1) else none
  else none

theorem attempt_exact {s : State} {b : Bool} (out : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  let k := s.2.length
  dsimp only [attempt] at out
  split at out
  · rename_i shape
    split at out
    · rename_i yes
      change s.2 = board k at shape
      have same : Satisfiable s ↔ Satisfiable (s.1,board k ++ []) := by
        obtain ⟨g,f⟩ := s
        dsimp only at shape ⊢
        rw [shape,List.append_nil]
      have aff : XORSAT.Satisfiable s.1 ↔ Satisfiable (s.1, ([] : CNF Nat)) := by
        simp [XORSAT.Satisfiable,Satisfiable,CNF.eval_nil]
      have emptyOutside : ∀ v ∈ CNF.vars ([] : CNF Nat), v ∉ targetNames k := by
        intro v hv
        obtain ⟨r,hr,_,_⟩ := CNF.mem_vars.mp hv
        exact (List.not_mem_nil hr).elim
      have erase := erase_with_exterior yes emptyOutside
      rw [← Option.some.inj out,XORSAT.solve_eq_true_iff]
      exact aff.trans (erase.symm.trans same.symm)
    · contradiction
  · contradiction

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt s).orElse (fun _ => ArmImage.solveMixed cap s)

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => ArmImage.solveMixed_exact) out

#print axioms kernel_exact
#print axioms envelope_exact
#print axioms complete_exact
#print axioms fibre_necessary
#print axioms fibre_sufficient
#print axioms safe_exact
#print axioms admission_exact
#print axioms erase_with_exterior
#print axioms attempt_exact
#print axioms solveMixed_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair
