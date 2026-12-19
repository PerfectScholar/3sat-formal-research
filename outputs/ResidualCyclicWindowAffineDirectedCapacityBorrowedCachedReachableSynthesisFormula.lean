import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

abbrev Numbered := Plan × Nat
abbrev Slot := Numbered × Bool

def slots (ps : List Plan) : List Slot :=
  ps.zipIdx.flatMap fun q => [(q,false),(q,true)]

def label (s : Slot) : Nat :=
  2 * s.1.2 + (if s.2 then 1 else 0)

def kept (s : Slot) : Clause Nat :=
  remaining (target s.1.1) (dropped s.1.1)

def witnessAt (s : Slot) : Lit :=
  if s.2 then s.1.1.2.2.1 else s.1.1.2.1.1

def outputAt (s : Slot) (second : Bool) : Lit :=
  let r := kept s
  let first := r.getD 0 (0,false)
  if second && decide (1 < r.length) then r.getD 1 (0,false) else first

def moveAt (s : Slot) (second : Bool) : Move :=
  (witnessAt s,outputAt s second)

def localOK (p : Cached.Position) (s : Slot) (second : Bool) : Bool :=
  (kept s).contains (outputAt s second) &&
    Cached.stable p.1 p.2.1 (target s.1.1) (dropped s.1.1) (moveAt s second)

def canMeet (o : PinOracle) (s t : Slot) : Bool :=
  s.1.2 != t.1.2 &&
    Shared.check o.1 (Reachable.antecedents o.2 s.1.1 t.1.1 (moveAt s false) (moveAt t false))

def compatibleOutputs (o : PinOracle) (s t : Slot) (x y : Bool) : Bool :=
  pinCompatible o (outputAt s x) (outputAt t y)

def emit (good : Bool) (row : Clause Nat) : CNF Nat :=
  if good then [] else [row]

def localRules (p : Cached.Position) (s : Slot) : CNF Nat :=
  [false,true].flatMap fun b => emit (localOK p s b) [(label s,!b)]

def jointRules (o : PinOracle) (s t : Slot) : CNF Nat :=
  if canMeet o s t then
    [false,true].flatMap fun x => [false,true].flatMap fun y =>
      emit (compatibleOutputs o s t x y) [(label s,!x),(label t,!y)]
  else []

def rules (p : Cached.Position) (ps : List Plan) : CNF Nat :=
  let todo := slots ps
  (todo.flatMap (localRules p)) ++ (todo.flatMap fun s => todo.flatMap (jointRules p.1 s))

def localCondition (p : Cached.Position) (ps : List Plan) (a : Nat → Bool) : Prop :=
  ∀ s ∈ slots ps, localOK p s (a (label s)) = true

def jointCondition (p : Cached.Position) (ps : List Plan) (a : Nat → Bool) : Prop :=
  ∀ s ∈ slots ps, ∀ t ∈ slots ps, canMeet p.1 s t = true →
    compatibleOutputs p.1 s t (a (label s)) (a (label t)) = true

private theorem emit_width (ok : Bool) {row : Clause Nat} (narrow : row.length ≤ 2) :
    Binary (emit ok row) := by
  cases ok
  · intro r seen
    obtain rfl := List.mem_singleton.mp seen
    exact narrow
  · intro r seen
    exact (List.not_mem_nil seen).elim

private theorem append_width {a b : CNF Nat} (ha : Binary a) (hb : Binary b) : Binary (a ++ b) := by
  intro r used
  exact (List.mem_append.mp used).elim (ha r) (hb r)

private theorem flat_width {A : Type} {r : A → CNF Nat} {ls : List A}
    (narrow : ∀ i ∈ ls, Binary (r i)) : Binary (ls.flatMap r) := by
  intro c used
  obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp used
  exact narrow i hi _ hc

private theorem local_width (p : Cached.Position) (s : Slot) : Binary (localRules p s) :=
  flat_width (fun b _ => emit_width (localOK p s b) (by decide : 1 ≤ 2))

private theorem joint_width (o : PinOracle) (s t : Slot) : Binary (jointRules o s t) := by
  unfold jointRules
  split
  · apply flat_width
    intro x _
    exact flat_width (fun y _ => emit_width (compatibleOutputs o s t x y) (by decide : 2 ≤ 2))
  · intro r used
    exact (List.not_mem_nil used).elim

theorem rules_width (p : Cached.Position) (ps : List Plan) : Binary (rules p ps) :=
  append_width (flat_width fun s _ => local_width p s)
    (flat_width fun s _ => flat_width fun t _ => joint_width p.1 s t)

private theorem eval_flat {A : Type} (a : Nat → Bool) (xs : List A) (make : A → CNF Nat) :
    CNF.eval a (xs.flatMap make) = true ↔ ∀ x ∈ xs, (make x).eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h x hx
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    exact h _ (List.mem_flatMap.mpr ⟨x,hx,hc⟩)
  · intro h c hc
    obtain ⟨x,hx,member⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff ..).mp (h x hx) _ member

private theorem eval_local (a : Nat → Bool) (p : Cached.Position) (s : Slot) :
    (localRules p s).eval a = true ↔ localOK p s (a (label s)) = true := by
  rw [localRules,eval_flat]
  have one (b : Bool) :
      (emit (localOK p s b) [(label s,!b)]).eval a = true ↔
        (a (label s) = b → localOK p s b = true) := by
    cases ok : localOK p s b <;> cases actual : a (label s) <;> cases b <;>
      simp [emit,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,actual]
  constructor
  · intro h
    exact (one _).mp (h _ (by cases a (label s) <;> simp)) rfl
  · intro h b _
    exact (one b).mpr (fun chosen => chosen ▸ h)

private theorem eval_joint (a : Nat → Bool) (o : PinOracle) (s t : Slot) :
    (jointRules o s t).eval a = true ↔ canMeet o s t = true →
      compatibleOutputs o s t (a (label s)) (a (label t)) = true := by
  cases meet : canMeet o s t with
  | false => simp [jointRules,meet,CNF.eval_nil]
  | true =>
    simp only [jointRules,meet,ite_true]
    rw [eval_flat]
    have one (x y : Bool) :
        (emit (compatibleOutputs o s t x y) [(label s,!x),(label t,!y)]).eval a = true ↔
          (a (label s) = x → a (label t) = y → compatibleOutputs o s t x y = true) := by
      cases ok : compatibleOutputs o s t x y <;>
        cases hx : a (label s) <;> cases hy : a (label t) <;> cases x <;> cases y <;>
        simp [emit,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy]
    constructor
    · intro h _
      let make (x y : Bool) := emit (compatibleOutputs o s t x y) [(label s,!x),(label t,!y)]
      have row := (eval_flat a [false,true] (make (a (label s)))).mp
        (h _ (by cases a (label s) <;> simp))
      exact (one _ _).mp (row _ (by cases a (label t) <;> simp)) rfl rfl
    · intro h x _
      apply (eval_flat a [false,true] (fun y =>
        emit (compatibleOutputs o s t x y) [(label s,!x),(label t,!y)])).mpr
      intro y _
      exact (one x y).mpr fun hx hy => by simpa only [hx,hy] using h True.intro

theorem rules_exact (p : Cached.Position) (ps : List Plan) (a : Nat → Bool) :
    (rules p ps).eval a = true ↔ localCondition p ps a ∧ jointCondition p ps a := by
  unfold rules localCondition jointCondition
  simp only [CNF.eval_append,Bool.and_eq_true,eval_flat,eval_local,eval_joint]

def decode (a : Nat → Bool) (n : Numbered) : Plan :=
  let x : Slot := (n,false)
  let y : Slot := (n,true)
  (n.1.1,(moveAt x (a (label x)),moveAt y (a (label y))))

def decoded (a : Nat → Bool) (ps : List Plan) : List Plan :=
  ps.zipIdx.map (decode a)

@[simp] theorem decode_target (a : Nat → Bool) (n : Numbered) :
    target (decode a n) = target n.1 := rfl

@[simp] theorem decode_drop (a : Nat → Bool) (n : Numbered) :
    dropped (decode a n) = dropped n.1 := rfl

@[simp] theorem decode_witness (a : Nat → Bool) (n : Numbered) :
    witness (decode a n) = witness n.1 := rfl

theorem decoded_target_order (a : Nat → Bool) (ps : List Plan) :
    (decoded a ps).map target = ps.map target := by
  simp only [decoded,List.map_map,Function.comp_def,decode_target]
  change List.map (target ∘ Prod.fst) ps.zipIdx = List.map target ps
  rw [← List.map_map,List.zipIdx_map_fst]

private theorem slot_mem {ps : List Plan} {n : Numbered} (used : n ∈ ps.zipIdx) (s : Bool) :
    (n,s) ∈ slots ps := List.mem_flatMap.mpr ⟨n,used,by cases s <;> simp⟩

theorem decoded_locally_valid {p : Cached.Position} {ps : List Plan} {a : Nat → Bool}
    (good : localCondition p ps a) {n : Numbered} (used : n ∈ ps.zipIdx) :
    ∀ m ∈ [(decode a n).2.1,(decode a n).2.2],
      m.2 ∈ remaining (target (decode a n)) (dropped (decode a n)) ∧
      Cached.stable p.1 p.2.1 (target (decode a n)) (dropped (decode a n)) m = true := by
  intro m member
  have one (s : Bool) : (moveAt (n,s) (a (label (n,s)))).2 ∈ remaining (target n.1) (dropped n.1) ∧
      Cached.stable p.1 p.2.1 (target n.1) (dropped n.1) (moveAt (n,s) (a (label (n,s)))) = true := by
    obtain ⟨here,stable⟩ := Bool.and_eq_true_iff.mp (good _ (slot_mem used s))
    exact ⟨List.contains_iff_mem.mp here,stable⟩
  rcases List.mem_pair.mp member with rfl | rfl
  · exact one false
  · exact one true

private theorem index_determines {ps : List Plan} {s t : Numbered} (hs : s ∈ ps.zipIdx)
    (ht : t ∈ ps.zipIdx) (index : s.2 = t.2) : s = t := by
  have found := List.mem_zipIdx_iff_getElem?.mp hs
  have found' := List.mem_zipIdx_iff_getElem?.mp ht
  rw [index,found'] at found
  exact Prod.ext (Option.some.inj found.symm) index

theorem decoded_pairs {p : Cached.Position} {ps : List Plan} {a : Nat → Bool}
    (good : jointCondition p ps a) {q r : Plan} (hq : q ∈ decoded a ps) (hr : r ∈ decoded a ps) :
    Reachable.together p.1 q r = true := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hq
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  rw [Reachable.together_exact]
  by_cases eq : s.2 = t.2
  · exact Or.inl (congrArg (decode a) (index_determines hs ht eq))
  · apply Or.inr
    have one (i j : Bool) :
        Shared.check p.1.1 (Reachable.antecedents p.1.2 (decode a s) (decode a t)
          (moveAt (s,i) (a (label (s,i)))) (moveAt (t,j) (a (label (t,j))))) = true →
        pinCompatible p.1 (outputAt (s,i) (a (label (s,i)))) (outputAt (t,j) (a (label (t,j)))) = true := by
      intro possible
      apply good _ (slot_mem hs i) _ (slot_mem ht j)
      have ne : (s.2 != t.2) = true := bne_iff_ne.mpr eq
      simp only [canMeet,ne,Bool.true_and]
      exact possible
    intro m hm n hn
    rcases List.mem_pair.mp hm with rfl | rfl <;> rcases List.mem_pair.mp hn with rfl | rfl
    · exact one false false
    · exact one false true
    · exact one true false
    · exact one true true

theorem output_covers {s : Slot} (narrow : (kept s).length ≤ 2) {x : Lit} (used : x ∈ kept s) :
    x = outputAt s false ∨ x = outputAt s true := by
  unfold outputAt
  generalize shape : kept s = r at *
  rcases r with _ | ⟨first,_ | ⟨second,_ | ⟨third,tail⟩⟩⟩
  · simp at used
  · exact Or.inl (List.mem_singleton.mp used)
  · simpa using List.mem_pair.mp used
  · simp at narrow

theorem labels_injective {ps : List Plan} {s t : Slot} (hs : s ∈ slots ps) (ht : t ∈ slots ps)
    (eq : label s = label t) : s = t := by
  obtain ⟨n,hn,seen⟩ := List.mem_flatMap.mp hs
  obtain ⟨m,hm,got⟩ := List.mem_flatMap.mp ht
  rcases List.mem_pair.mp seen with rfl | rfl <;> rcases List.mem_pair.mp got with rfl | rfl
  · have atSame : n.2 = m.2 := by
      change 2 * n.2 = 2 * m.2 at eq
      omega
    rw [index_determines hn hm atSame]
  · change 2 * n.2 = 2 * m.2 + 1 at eq
    omega
  · change 2 * n.2 + 1 = 2 * m.2 at eq
    omega
  · have atSame : n.2 = m.2 := by
      change 2 * n.2 + 1 = 2 * m.2 + 1 at eq
      omega
    rw [index_determines hn hm atSame]

/-- A simultaneous solution using arbitrary allowed replacements is represented
by the Boolean labels whenever each retained row has width at most two. -/
theorem rules_complete {p : Cached.Position} {ps : List Plan} (wanted : Slot → Lit)
    (width : ∀ s ∈ slots ps, (kept s).length ≤ 2)
    (localSound : ∀ s ∈ slots ps, wanted s ∈ kept s ∧
      Cached.stable p.1 p.2.1 (target s.1.1) (dropped s.1.1) (witnessAt s,wanted s) = true)
    (jointSound : ∀ s ∈ slots ps, ∀ t ∈ slots ps, canMeet p.1 s t = true →
      pinCompatible p.1 (wanted s) (wanted t) = true) :
    (rules p ps).Satisfiable := by
  classical
  let a (v : Nat) : Bool := if ∃ s ∈ slots ps, label s = v ∧ wanted s ≠ outputAt s false then true else false
  have reads (s : Slot) (hs : s ∈ slots ps) : outputAt s (a (label s)) = wanted s := by
    by_cases chosen : wanted s = outputAt s false
    · have no : ¬ ∃ t ∈ slots ps, label t = label s ∧ wanted t ≠ outputAt t false := by
        rintro ⟨t,used,same,missed⟩
        have eq := labels_injective used hs same
        exact missed (eq.symm ▸ chosen)
      rw [show a (label s) = false from ite_eq_right no]
      exact chosen.symm
    · have yes : ∃ t ∈ slots ps, label t = label s ∧ wanted t ≠ outputAt t false :=
        ⟨s,hs,rfl,chosen⟩
      rw [show a (label s) = true from ite_eq_left yes]
      exact ((output_covers (width s hs) (localSound s hs).1).resolve_left chosen).symm
  refine ⟨a,(rules_exact p ps a).mpr ⟨?_,?_⟩⟩
  · intro s hs
    obtain ⟨part,stable⟩ := localSound s hs
    simpa only [localOK,moveAt,reads s hs,Bool.and_eq_true,List.contains_iff_mem] using And.intro part stable
  · intro s hs t ht possible
    simpa only [compatibleOutputs,reads s hs,reads t ht] using jointSound s hs t ht possible

#print axioms rules_width
#print axioms rules_exact
#print axioms decoded_locally_valid
#print axioms decoded_pairs
#print axioms rules_complete

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis
