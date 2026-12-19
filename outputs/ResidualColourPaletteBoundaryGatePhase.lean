import ResidualColourPaletteBoundaryHeadBudgetNative
import ResidualBinaryTorsoUnitConsequences

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

open Cslib.Logic.PL
open HeadBudget (Packet compilePackets blockEquation blockRows)
open SharedHead (gateRows gate_exact)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitConsequences
  (entails entails_exact rejects rejects_exact Forces)
open SignedPropagationSubstitution (Substitution eval_rename_clause)

set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

abbrev Input := List Packet × CNF Nat
abbrev Phase := GuardImplicationTable.Oracle × Literal Nat
abbrev ChoiceBits := Literal Nat × Bool

def board (q : Input) : CNF Nat := (compilePackets q.1).1 ++ q.2

def Model (q : Input) (a : Nat → Bool) : Prop :=
  (board q).eval a = true ∧ (compilePackets q.1).2.Holds a

def Feasible (q : Input) : Prop := ∃ a,Model q a

def narrow (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

theorem narrow_iff (f : CNF Nat) : narrow f = true ↔ ∀ c ∈ f,c.length ≤ 2 := by
  simp [narrow,List.all_eq_true]

theorem board_width {q : Input} (h : narrow q.2 = true) : ∀ c ∈ board q,c.length ≤ 2 := by
  intro c hc
  rcases List.mem_append.mp hc with generated | ext
  · obtain ⟨p,_,row⟩ := List.mem_flatMap.mp generated
    rcases List.mem_append.mp row with gate | tail
    · rcases List.mem_pair.mp gate with rfl | rfl <;> exact Nat.le_refl 2
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
      exact Nat.le_refl 2
  · exact (narrow_iff q.2).mp h _ ext

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def forced (d : Phase) (l : Literal Nat) : Option Bool :=
  if entails (d.1,[d.2],l) then some true
  else if entails (d.1,[d.2],flip l) then some false else none

def inspect (d : Phase) (p : Packet) : Option ChoiceBits :=
  ((forced d (Native.carry p.1.1)).map fun b => (Native.carry p.1.2,b)).orElse fun _ =>
    (forced d (Native.carry p.1.2)).map fun b => (Native.carry p.1.1,b)

def Applies (p : Packet) (m : ChoiceBits) (a : Nat → Bool) : Prop :=
  (m.1 = Native.carry p.1.2 ∧ (Native.carry p.1.1).eval a = m.2) ∨
  (m.1 = Native.carry p.1.1 ∧ (Native.carry p.1.2).eval a = m.2)

private theorem forces_pin {f : CNF Nat} {p l : Literal Nat} (valid : Forces f [p] l)
    (a : Nat → Bool) (yes : f.eval a = true) (pin : p.eval a = true) : l.eval a = true := by
  apply (Literal.eval_eq_true_iff ..).mpr
  apply valid a yes
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact (Literal.eval_eq_true_iff ..).mp pin

theorem forced_sound {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {p l : Literal Nat} {b : Bool} (found : forced (GuardImplicationTable.build f,p) l = some b)
    (a : Nat → Bool) (yes : f.eval a = true) (pin : p.eval a = true) : l.eval a = b := by
  unfold forced at found
  split at found
  next test =>
    have eq := forces_pin ((entails_exact width [p] l).mp test) a yes pin
    simpa using eq.trans (Option.some.inj found)
  next _ =>
    split at found
    next test =>
      have eq := forces_pin ((entails_exact width [p] (flip l)).mp test) a yes pin
      have off : l.eval a = false := by
        cases hx : a l.1 <;> cases hs : l.2 <;> simp_all [flip,Literal.eval]
      exact off.trans (Option.some.inj found)
    next _ => cases found

theorem inspect_sound {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {p : Packet} {l : Literal Nat} {m : ChoiceBits}
    (found : inspect (GuardImplicationTable.build f,l) p = some m)
    (a : Nat → Bool) (yes : f.eval a = true) (pin : l.eval a = true) : Applies p m a := by
  unfold inspect at found
  cases h₁ : forced (GuardImplicationTable.build f,l) (Native.carry p.1.1) with
  | some b =>
    simp only [h₁,Option.map_some,Option.orElse_some,Option.some.injEq] at found
    subst m
    exact .inl ⟨rfl, forced_sound width h₁ a yes pin⟩
  | none =>
    cases h₂ : forced (GuardImplicationTable.build f,l) (Native.carry p.1.2) with
    | none => simp [h₁,h₂] at found
    | some b =>
      simp only [h₁,h₂,Option.map_none,Option.orElse_none,Option.map_some,Option.some.injEq] at found
      subst m
      exact .inr ⟨rfl,forced_sound width h₂ a yes pin⟩

def readPlan (p : List (Option ChoiceBits)) : Option (List ChoiceBits) :=
  if p.all Option.isSome then some (p.map fun x => x.getD ((0,true),false)) else none

def plan (d : Phase) (ps : List Packet) : Option (List ChoiceBits) :=
  readPlan (ps.map (inspect d))

theorem read_plan_at {ps : List Packet} {d : Phase} {records : List ChoiceBits}
    (found : plan d ps = some records) {q : Packet × Nat} (hit : q ∈ ps.zipIdx) :
    ∃ m,records[q.2]? = some m ∧ inspect d q.1 = some m := by
  have here : ps[q.2]? = some q.1 := List.mem_zipIdx_iff_getElem?.mp hit
  rcases h : inspect d q.1 with _ | m
  · have someFalse : none ∈ ps.map (inspect d) := List.mem_map.mpr ⟨q.1,List.mem_of_getElem? here,h⟩
    have impossible : (ps.map (inspect d)).all Option.isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro all
      have dead := List.all_eq_true.mp all _ someFalse
      cases dead
    simp [plan,readPlan,impossible] at found
  · unfold plan readPlan at found
    split at found
    next _ =>
      cases found
      exact ⟨m,by simp [List.getElem?_map,here,h],rfl⟩
    next _ => cases found

theorem plan_size {ps : List Packet} {d : Phase} {records : List ChoiceBits}
    (found : plan d ps = some records) : records.length = ps.length := by
  unfold plan readPlan at found
  split at found
  next _ => cases found; simp
  next _ => cases found

def choice (pin : Literal Nat) (m : ChoiceBits) (isLeft : Bool) : Literal Nat :=
  if isLeft then if m.2 then pin else m.1 else if m.2 then m.1 else flip pin

def substitution (pin : Literal Nat) (P : List ChoiceBits) : Substitution Nat := fun x =>
  if x % 2 = 0 then (x,false)
  else match P[x/4]? with
  | none => (x,false)
  | some m =>
    let chosen := choice pin m (x % 4 == 1)
    (chosen.1,!chosen.2)

private abbrev restoreValues := @SignedPropagationSubstitution.restore Nat
private abbrev renameLiteral := @SignedPropagationSubstitution.rename Nat

theorem source_unchanged (pin : Literal Nat) (records : List ChoiceBits) (a : Nat → Bool) (v : Nat) :
    restoreValues (substitution pin records) a (Native.source v) = a (Native.source v) := by
  have even : Native.source v % 2 = 0 := by unfold Native.source; omega
  simp [restoreValues,SignedPropagationSubstitution.restore,substitution,even,SignedPropagationSubstitution.signedValue]

private theorem eval_carry (a : Nat → Bool) (l : Literal Nat) :
    (Native.carry l).eval a = l.eval (a ∘ Native.source) := by
  rcases l with ⟨_,_⟩
  rfl

private theorem carry_unchanged (pin : Literal Nat) (records : List ChoiceBits) (a : Nat → Bool)
    (l : Literal Nat) : (Native.carry l).eval (restoreValues (substitution pin records) a) = (Native.carry l).eval a := by
  simp [Literal.eval,Native.carry,source_unchanged]

private theorem eval_choice (a : Nat → Bool) (l : Literal Nat) :
    SignedPropagationSubstitution.signedValue (a l.1) (!l.2) = l.eval a := by
  change SignedPropagationSubstitution.signedValue (a l.1) (!l.2) = (a l.1 == l.2)
  cases a l.1 <;> cases l.2 <;> rfl

theorem reads_choices (pin : Literal Nat) (records : List ChoiceBits) (a : Nat → Bool)
    {i : Nat} {m : ChoiceBits} (atIndex : records[i]? = some m) :
    restoreValues (substitution pin records) a (Native.left i) = (choice pin m true).eval a ∧
    restoreValues (substitution pin records) a (Native.right i) = (choice pin m false).eval a := by
  have l₂ : Native.left i % 2 ≠ 0 := by unfold Native.left; omega
  have l₄ : Native.left i % 4 = 1 := by unfold Native.left; omega
  have li : Native.left i / 4 = i := by unfold Native.left; omega
  have r₂ : Native.right i % 2 ≠ 0 := by unfold Native.right; omega
  have r₄ : Native.right i % 4 = 3 := by unfold Native.right; omega
  have ri : Native.right i / 4 = i := by unfold Native.right; omega
  simp [restoreValues,SignedPropagationSubstitution.restore,substitution,l₂,l₄,li,r₂,r₄,ri,atIndex,eval_choice]

private theorem flipped_eval (a : Nat → Bool) (l : Literal Nat) :
    (flip l).eval a = !l.eval a := by
  change (a l.1 == !l.2) = !(a l.1 == l.2)
  cases a l.1 <;> cases l.2 <;> rfl

theorem choices_gate {p : Packet} {m : ChoiceBits} {a : Nat → Bool}
    (good : Applies p m a) {pin : Literal Nat} (pinned : pin.eval a = true) :
    (choice pin m true).eval a = ((Native.carry p.1.1).eval a || (Native.carry p.1.2).eval a) ∧
      (choice pin m false).eval a = ((choice pin m true).eval a ^^
        (Native.carry p.1.1).eval a ^^ (Native.carry p.1.2).eval a) := by
  rcases m with ⟨kept,b⟩
  rcases good with ⟨rfl,l⟩ | ⟨rfl,r⟩
  · cases b <;> cases h : (Native.carry p.1.2).eval a <;> simp [choice,pinned,l,h,flipped_eval]
  · cases b <;> cases h : (Native.carry p.1.1).eval a <;> simp [choice,pinned,r,h,flipped_eval]

def reduced (q : Input) (pin : Literal Nat) (records : List ChoiceBits) : CNF Nat :=
  [[pin]] ++ (board q).map (fun c => c.map (renameLiteral (substitution pin records)))

private theorem renamed_eval (s : Substitution Nat) (f : CNF Nat) (a : Nat → Bool) :
    CNF.eval a (f.map fun r => r.map (renameLiteral s)) = f.eval (restoreValues s a) := by
  induction f with
  | nil => rfl
  | cons c f ih => simp only [List.map_cons,CNF.eval_cons,renameLiteral,eval_rename_clause,ih,restoreValues]

theorem reduced_eval (q : Input) (pin : Literal Nat) (records : List ChoiceBits) (a : Nat → Bool) :
    (reduced q pin records).eval a = true ↔
      pin.eval a = true ∧ (board q).eval (restoreValues (substitution pin records) a) = true := by
  simp [reduced,CNF.eval_cons,Clause.eval_cons,renamed_eval,Bool.and_eq_true]

theorem reduced_width {q : Input} (h : narrow q.2 = true) (pin : Literal Nat) (records : List ChoiceBits) :
    ∀ c ∈ reduced q pin records,c.length ≤ 2 := by
  intro c seen
  rcases List.mem_append.mp seen with singleton | mapped
  · rcases List.mem_singleton.mp singleton with rfl
    exact Nat.le_succ 1
  · obtain ⟨r,old,rfl⟩ := List.mem_map.mp mapped
    simpa only [List.length_map] using board_width h _ old

private theorem gate_in_board {q : Input} {i : Packet × Nat} (seen : i ∈ q.1.zipIdx)
    {a : Nat → Bool} (actual : (board q).eval a = true) :
    (gateRows i.2 i.1.1).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  exact (CNF.eval_eq_true_iff ..).mp actual _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i,seen,List.mem_append_left _ hc⟩))

private theorem gate_in_model {q : Input} {i : Packet × Nat} (seen : i ∈ q.1.zipIdx)
    {a : Nat → Bool} (actual : Model q a) :
    a (Native.left i.2) = ((Native.carry i.1.1.1).eval a || (Native.carry i.1.1.2).eval a) ∧
    a (Native.right i.2) = (a (Native.left i.2) ^^
      (Native.carry i.1.1.1).eval a ^^ (Native.carry i.1.1.2).eval a) := by
  simp only [eval_carry]
  exact (gate_exact i.2 i.1.1 a).mp ⟨gate_in_board seen actual.1,
    actual.2 _ (List.mem_map_of_mem seen)⟩

private theorem fix_model {q : Input} (h : narrow q.2 = true)
    {v : Nat} {b : Bool} {records : List ChoiceBits}
    (found : plan (GuardImplicationTable.build (board q),(Native.source v,b)) q.1 = some records)
    {a : Nat → Bool} (actual : Model q a) (pinned : Literal.eval a (Native.source v,b) = true) :
    restoreValues (substitution (Native.source v,b) records) a = a := by
  funext x
  by_cases even : x % 2 = 0
  · simp [restoreValues,SignedPropagationSubstitution.restore,substitution,even,SignedPropagationSubstitution.signedValue]
  by_cases present : x/4 < q.1.length
  · let i := x/4
    let p := q.1[i]'present
    have seen : (p,i) ∈ q.1.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨present,rfl⟩)
    obtain ⟨m,hit,forced⟩ := read_plan_at found seen
    have good := inspect_sound (board_width h) forced a actual.1 pinned
    obtain ⟨l₁,r₁⟩ := reads_choices (Native.source v,b) records a hit
    obtain ⟨l₂,r₂⟩ := choices_gate good pinned
    obtain ⟨l₃,r₃⟩ := gate_in_model seen actual
    by_cases left : x % 4 = 1
    · have same : x = Native.left i := by unfold i Native.left; omega
      rw [same,l₁,l₂,← l₃]
    · have same : x = Native.right i := by unfold i Native.right; omega
      rw [same,r₁,r₂,l₂,← l₃,← r₃]
  · have off : records[x/4]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [plan_size found]; omega)
    simp [restoreValues,SignedPropagationSubstitution.restore,substitution,even,off,
      SignedPropagationSubstitution.signedValue]

theorem branch_model {q : Input} (h : narrow q.2 = true) {v : Nat} {b : Bool} {records : List ChoiceBits}
    (found : plan (GuardImplicationTable.build (board q),(Native.source v,b)) q.1 = some records)
    {a : Nat → Bool} (yes : (reduced q (Native.source v,b) records).eval a = true) :
    let t := SignedPropagationSubstitution.restore (substitution (Native.source v,b) records) a
    Model q t ∧ Literal.eval t (Native.source v,b) = true := by
  let pin : Literal Nat := (Native.source v,b)
  let full := restoreValues (substitution pin records) a
  obtain ⟨pinned,actual⟩ := (reduced_eval q pin records a).mp yes
  have fullPin : pin.eval full = true := by
    change (restoreValues (substitution pin records) a (Native.source v) == b) = true
    rw [source_unchanged]
    exact pinned
  refine ⟨⟨actual,?_⟩,fullPin⟩
  intro e he
  obtain ⟨i,seen,rfl⟩ := List.mem_map.mp he
  obtain ⟨m,hit,known⟩ := read_plan_at found seen
  have agrees := inspect_sound (board_width h) known full actual fullPin
  have shift : Applies i.1 m a := by simpa only [full,Applies,carry_unchanged] using agrees
  obtain ⟨l₁,r₁⟩ := reads_choices pin records a hit
  obtain ⟨l₂,r₂⟩ := choices_gate shift pinned
  apply ((gate_exact i.2 i.1.1 full).mpr ?_).2
  simp only [← eval_carry,full,carry_unchanged]
  exact ⟨l₁.trans l₂,r₁.trans (by rw [r₂,l₁])⟩

theorem branch_fixed {q : Input} (h : narrow q.2 = true) {v : Nat} {b : Bool} {records : List ChoiceBits}
    (found : plan (GuardImplicationTable.build (board q),(Native.source v,b)) q.1 = some records)
    {a : Nat → Bool} (actual : Model q a) (pinned : Literal.eval a (Native.source v,b) = true) :
    SignedPropagationSubstitution.restore (substitution (Native.source v,b) records) a = a :=
  fix_model h found actual pinned

theorem branch_exact {q : Input} (h : narrow q.2 = true) {v : Nat} {b : Bool} {records : List ChoiceBits}
    (found : plan (GuardImplicationTable.build (board q),(Native.source v,b)) q.1 = some records) :
    (reduced q (Native.source v,b) records).Satisfiable ↔
      ∃ a,Model q a ∧ Literal.eval a (Native.source v,b) = true := by
  let pin : Literal Nat := (Native.source v,b)
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨_,branch_model h found yes⟩
  · rintro ⟨a,model,pinned⟩
    exact ⟨a,(reduced_eval q pin records a).mpr ⟨pinned,by rw [fix_model h found model pinned]; exact model.1⟩⟩

abbrev Prepared := List Packet × CNF Nat × GuardImplicationTable.Oracle

def prepare (q : Input) : Prepared :=
  let C := board q
  (q.1,C,GuardImplicationTable.build C)

def check (d : Prepared) (pin : Literal Nat) : Option Bool :=
  if rejects (d.2.2,[pin]) then some false
  else (plan (d.2.2,pin) d.1).map fun records =>
    Cslib.Complexity.TwoSAT.solve ([[pin]] ++ d.2.1.map (fun c => c.map (renameLiteral (substitution pin records))))

def unite (p : Option Bool × Option Bool) : Option Bool :=
  match p with
  | (some true,_) | (_,some true) => some true
  | (some false,some false) => some false
  | _ => none

def tryPivot (d : Prepared) (v : Nat) : Option Bool :=
  unite (check d (Native.source v,false),check d (Native.source v,true))

def pivots (ps : List Packet) : List Nat :=
  0 :: ps.flatMap (fun p => [p.1.1.1,p.1.2.1])

def solve (q : Input) : Option Bool :=
  if narrow q.2 then (pivots q.1).findSome? (tryPivot (prepare q)) else none

theorem check_exact {q : Input} (wide : narrow q.2 = true) {v : Nat} {phase out : Bool}
    (hit : check (prepare q) (Native.source v,phase) = some out) :
    out = true ↔ ∃ a,Model q a ∧ Literal.eval a (Native.source v,phase) = true := by
  unfold check prepare at hit
  dsimp at hit
  split at hit
  next dead =>
    have no : ¬ ∃ a,Model q a ∧ Literal.eval a (Native.source v,phase) = true := by
      rintro ⟨a,model,pin⟩
      apply (rejects_exact (board_width wide) _).mp dead
      refine ⟨a,model.1,?_⟩
      intro r hr
      rcases List.mem_singleton.mp hr with rfl
      exact (Literal.eval_eq_true_iff ..).mp pin
    cases hit
    exact ⟨fun absurd => Bool.noConfusion absurd,fun contradiction => False.elim (no contradiction)⟩
  next _ =>
    obtain ⟨records,planHit,equation⟩ := Option.map_eq_some_iff.mp hit
    rw [← equation]
    change Cslib.Complexity.TwoSAT.solve (reduced q (Native.source v,phase) records) = true ↔ _
    rw [Cslib.Complexity.TwoSAT.solve_eq_true_iff_mem,Cslib.Complexity.mem_TwoSAT,
      and_iff_right (reduced_width wide _ _)]
    exact branch_exact wide planHit

private theorem unite_exact {r s : Option Bool} {R S : Prop} {out : Bool}
    (hr : ∀ b,r = some b → (b = true ↔ R)) (hs : ∀ b,s = some b → (b = true ↔ S))
    (hit : unite (r,s) = some out) : out = true ↔ R ∨ S := by
  cases r with
  | none =>
    cases s with
    | none => cases hit
    | some b =>
      cases b with
      | false => cases hit
      | true =>
        cases hit
        exact ⟨fun _ => .inr ((hs true rfl).mp rfl),fun _ => rfl⟩
  | some a =>
    cases a with
    | true =>
      cases s <;> cases hit <;> exact ⟨fun _ => .inl ((hr true rfl).mp rfl),fun _ => rfl⟩
    | false =>
      cases s with
      | none => cases hit
      | some b =>
        cases b
        · cases hit
          simp [← hr false rfl,← hs false rfl]
        · cases hit
          exact ⟨fun _ => .inr ((hs true rfl).mp rfl),fun _ => rfl⟩

theorem try_pivot_exact {q : Input} (wide : narrow q.2 = true) {v : Nat} {out : Bool}
    (hit : tryPivot (prepare q) v = some out) : out = true ↔ Feasible q := by
  have split := unite_exact (fun _ h => check_exact wide h) (fun _ h => check_exact wide h) hit
  refine split.trans ⟨fun h => h.elim (fun ⟨a,m,_⟩ => ⟨a,m⟩) (fun ⟨a,m,_⟩ => ⟨a,m⟩),?_⟩
  rintro ⟨a,model⟩
  cases atPivot : a (Native.source v)
  · exact .inl ⟨a,model,(Literal.eval_eq_true_iff a (Native.source v,false)).mpr atPivot⟩
  · exact .inr ⟨a,model,(Literal.eval_eq_true_iff a (Native.source v,true)).mpr atPivot⟩

theorem solve_exact {q : Input} {out : Bool} (hit : solve q = some out) : out = true ↔ Feasible q := by
  unfold solve at hit
  split at hit
  next wide =>
    obtain ⟨v,_,chosen⟩ := List.exists_of_findSome?_eq_some hit
    exact try_pivot_exact wide chosen
  next _ => cases hit

def Determined (C : CNF Nat) (pin l : Literal Nat) : Prop :=
  Forces C [pin] l ∨ Forces C [pin] (flip l)

def Ready (q : Input) (v : Nat) : Prop :=
  ∀ (b : Bool) (p : Packet),p ∈ q.1 →
    Determined (board q) (Native.source v,b) (Native.carry p.1.1) ∨
    Determined (board q) (Native.source v,b) (Native.carry p.1.2)

theorem forced_total {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2)
    {pin l : Literal Nat} (h : Determined f pin l) :
    (forced (GuardImplicationTable.build f,pin) l).isSome = true := by
  rcases h with one | two
  · simp [forced,(entails_exact width [pin] l).mpr one]
  · cases test : entails (GuardImplicationTable.build f,[pin],l) <;>
      simp [forced,test,(entails_exact width [pin] (flip l)).mpr two]

theorem inspect_total {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2)
    {pin : Literal Nat} {p : Packet}
    (h : Determined f pin (Native.carry p.1.1) ∨ Determined f pin (Native.carry p.1.2)) :
    (inspect (GuardImplicationTable.build f,pin) p).isSome = true := by
  rcases h with one | two
  · obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp (forced_total width one)
    simp [inspect,h]
  · obtain ⟨x,h⟩ := Option.isSome_iff_exists.mp (forced_total width two)
    cases first : forced (GuardImplicationTable.build f,pin) (Native.carry p.1.1) <;>
      simp [inspect,first,h]

theorem ready_has_verdict {q : Input} (h : narrow q.2 = true) {v : Nat}
    (inList : v ∈ pivots q.1) (ready : Ready q v) : (solve q).isSome = true := by
  have phase (b : Bool) : (check (prepare q) (Native.source v,b)).isSome = true := by
    have all : (q.1.map (inspect (GuardImplicationTable.build (board q),(Native.source v,b)))).all Option.isSome = true := by
      rw [List.all_eq_true]
      intro res present
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp present
      exact inspect_total (board_width h) (ready b p hp)
    let table := GuardImplicationTable.build (board q)
    let pin : Literal Nat := (Native.source v,b)
    change (if rejects (table,[pin]) = true then some false
      else (plan (table,pin) q.1).map (fun records =>
        Cslib.Complexity.TwoSAT.solve (reduced q pin records))).isSome = true
    by_cases dead : rejects (table,[pin]) = true
    · rw [ite_eq_left dead]
      rfl
    · rw [ite_eq_right dead]
      change ((plan (GuardImplicationTable.build (board q),(Native.source v,b)) q.1).map _).isSome = true
      simp [plan,readPlan,all]
  obtain ⟨a,low⟩ := Option.isSome_iff_exists.mp (phase false)
  obtain ⟨b,high⟩ := Option.isSome_iff_exists.mp (phase true)
  have one : (tryPivot (prepare q) v).isSome = true := by
    rw [tryPivot,low,high]
    cases a <;> cases b <;> rfl
  rw [solve,ite_eq_left h]
  cases found : (pivots q.1).findSome? (tryPivot (prepare q)) with
  | none =>
    have miss := (List.findSome?_eq_none_iff.mp found) v inList
    simp [miss] at one
  | some _ => rfl

theorem anchored_ready (g : HeadBudget.Graph) (ctx : CNF Nat) : Ready (HeadBudget.allocate g,ctx) 0 := by
  intro b p hp
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
  have marker : Native.carry (HeadBudget.packet (Cslib.Complexity.VertexCover.approxCover g)
      (HeadBudget.edges g) v).1.1 = (Native.source 0,true) := rfl
  left
  rw [marker]
  have self : Forces (board (HeadBudget.allocate g,ctx)) [(Native.source 0,b)] (Native.source 0,b) :=
    fun _ _ ok => ok _ List.mem_cons_self
  cases b
  · exact .inr self
  · exact .inl self

theorem anchored_has_verdict (g : HeadBudget.Graph) {ctx : CNF Nat} (width : narrow ctx = true) :
    (solve (HeadBudget.allocate g,ctx)).isSome = true :=
  ready_has_verdict width List.mem_cons_self (anchored_ready g ctx)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase
