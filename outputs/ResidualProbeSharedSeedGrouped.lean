import ResidualProbeSharedSeedMinimumCoverage

/-! A bounded-width chain of conjunctions shares the same input tests across many seed supports. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Grouped

open Cslib.Logic.PL

abbrev Groups := List (List Nat)

def input (u : Nat) : Lit := (4*u,true)
def gate (i : Nat) : Lit := (4*i+1,true)
def chainLit (i : Nat) : Lit := (4*i+2,true)

def external (pins : Clause Nat) : Prop := ∀ l ∈ pins, ∃ u,l = input u

def hit (pins : Clause Nat) (g : List Nat) : Bool := g.any (fun u => pins.contains (input u))
def check (groups : Groups) (pins : Clause Nat) : Bool := groups.all (hit pins)

theorem check_iff {groups : Groups} {pins : Clause Nat} :
    check groups pins = true ↔ ∀ g ∈ groups,∃ u ∈ g,input u ∈ pins := by
  simp [check,hit,List.all_eq_true,List.any_eq_true]

def groupAt (gs : Groups) (i : Nat) : List Nat := gs[i]?.getD []

def implication (i u : Nat) : Clause Nat := [opposite (input u),gate i]
def gateRows (i : Nat) (g : List Nat) : CNF Nat := g.map (implication i)
def step (i : Nat) : Clause Nat := [opposite (chainLit i),opposite (gate i),chainLit (i+1)]

def core (gs : Groups) : CNF Nat :=
  [chainLit 0] :: (List.range gs.length).flatMap (fun i => gateRows i (groupAt gs i) ++ [step i])

def blocked (gs : Groups) : CNF Nat := core gs ++ [[opposite (chainLit gs.length)]]

theorem input_injective : Function.Injective input := by
  intro u v h
  have same := congrArg (fun x : Lit => x.1) h
  dsimp [input] at same
  omega

theorem step_mem {gs : Groups} {i : Nat} (hi : i < gs.length) : step i ∈ core gs := by
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_append_right _ (by simp)⟩

theorem implication_mem {gs : Groups} {i u : Nat} (hi : i < gs.length) (hu : u ∈ groupAt gs i) :
    implication i u ∈ core gs := by
  apply List.mem_cons_of_mem
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_append_left _ (List.mem_map_of_mem hu)⟩

private theorem check_take_step {gs : Groups} {i : Nat} (hi : i < gs.length) (pins : Clause Nat) :
    check (gs.take (i+1)) pins = (check (gs.take i) pins && hit pins (groupAt gs i)) := by
  rw [List.take_succ_eq_append_getElem hi,check,List.all_append]
  simp [check,groupAt,hi]

def model (gs : Groups) (pins : Clause Nat) (v : Nat) : Bool :=
  if v % 4 = 0 then pins.contains (input (v/4))
  else if v % 4 = 1 then hit pins (groupAt gs (v/4))
  else if v % 4 = 2 then check (gs.take (v/4)) pins else false

@[simp] theorem model_input (gs : Groups) (pins : Clause Nat) (u : Nat) :
    model gs pins (input u).1 = pins.contains (input u) := by
  have d : (4*u)/4 = u := by omega
  have r : (4*u)%4 = 0 := by omega
  simp [model,input,d,r]

@[simp] theorem model_gate (gs : Groups) (pins : Clause Nat) (i : Nat) :
    model gs pins (gate i).1 = hit pins (groupAt gs i) := by
  have d : (4*i+1)/4 = i := by omega
  have r : (4*i+1)%4 = 1 := by omega
  simp [model,gate,d,r]

@[simp] theorem model_prefix (gs : Groups) (pins : Clause Nat) (i : Nat) :
    model gs pins (chainLit i).1 = check (gs.take i) pins := by
  have d : (4*i+2)/4 = i := by omega
  have r : (4*i+2)%4 = 2 := by omega
  simp [model,chainLit,d,r]

theorem model_core (gs : Groups) (pins : Clause Nat) : (core gs).eval (model gs pins) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_cons.mp hr with rfl | later
  · refine (Clause.eval_eq_true_iff ..).mpr ⟨chainLit 0,by simp,?_⟩
    change model gs pins (chainLit 0).1 = true
    rw [model_prefix]
    rfl
  · obtain ⟨i,hi,near⟩ := List.mem_flatMap.mp later
    rcases List.mem_append.mp near with gateRow | stepRow
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp gateRow
      apply (Clause.eval_eq_true_iff ..).mpr
      cases signed : pins.contains (input u)
      · refine ⟨opposite (input u),by simp [implication],?_⟩
        change model gs pins (input u).1 = false
        rwa [model_input]
      · refine ⟨gate i,by simp [implication],?_⟩
        change model gs pins (gate i).1 = true
        rw [model_gate]
        exact List.any_eq_true.mpr ⟨u,hu,signed⟩
    · obtain rfl := List.mem_singleton.mp stepRow
      apply (Clause.eval_eq_true_iff ..).mpr
      cases left : check (gs.take i) pins
      · refine ⟨opposite (chainLit i),by simp [step],?_⟩
        change model gs pins (chainLit i).1 = false
        rwa [model_prefix]
      · cases right : hit pins (groupAt gs i)
        · refine ⟨opposite (gate i),by simp [step],?_⟩
          change model gs pins (gate i).1 = false
          rwa [model_gate]
        · refine ⟨chainLit (i+1),by simp [step],?_⟩
          change model gs pins (chainLit (i+1)).1 = true
          rw [model_prefix,check_take_step (List.mem_range.mp hi),left,right]
          rfl

theorem model_pins {gs : Groups} {pins : Clause Nat} (geometry : external pins) :
    ∀ l ∈ pins,model gs pins l.1 = l.2 := by
  intro l hl
  obtain ⟨u,rfl⟩ := geometry l hl
  exact (model_input ..).trans (List.contains_iff_mem.mpr hl)

theorem model_blocked {gs : Groups} {pins : Clause Nat} (miss : check gs pins = false) :
    (blocked gs).eval (model gs pins) = true := by
  rw [blocked,CNF.eval_append,model_core,Bool.true_and]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨opposite (chainLit gs.length),by simp,?_⟩
  change model gs pins (chainLit gs.length).1 = false
  rwa [model_prefix,List.take_length]

theorem prefix_derives {gs : Groups} {f : CNF Nat} (stored : core gs ⊆ f) {pins : Clause Nat} {i : Nat}
    (bound : i ≤ gs.length) (yes : check (gs.take i) pins = true) : Derives f pins (chainLit i) := by
  induction i with
  | zero => exact .row (r := [chainLit 0]) (stored (by simp [core])) (by simp) (by simp)
  | succ i ih =>
    have hi : i < gs.length := by omega
    rw [check_take_step hi,Bool.and_eq_true] at yes
    obtain ⟨u,inGroup,on⟩ := List.any_eq_true.mp yes.2
    have fromGroup : Derives f pins (gate i) := by
      apply Derives.row (stored (implication_mem hi inGroup)) (by simp [implication])
      intro q hq apart
      simp only [implication,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact (opposite_opposite (input u)).symm ▸ .pin (List.contains_iff_mem.mp on)
      · exact (apart rfl).elim
    apply Derives.row (stored (step_mem hi)) (by simp [step])
    intro q hq apart
    simp only [step,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (opposite_opposite (chainLit i)).symm ▸ ih hi.le yes.1
    · exact (opposite_opposite (gate i)).symm ▸ fromGroup
    · exact (apart rfl).elim

theorem derives_exact {gs : Groups} {pins : Clause Nat} (geometry : external pins) :
    Derives (core gs) pins (chainLit gs.length) ↔ check gs pins = true := by
  constructor
  · intro proof
    have yes := Minimum.Lists.Coverage.signed_consequence_true proof (model_core gs pins) (model_pins geometry)
    change model gs pins (chainLit gs.length).1 = true at yes
    rwa [model_prefix,List.take_length] at yes
  · intro yes
    exact prefix_derives (fun _ h => h) le_rfl (by simpa using yes)

theorem blocked_unique (gs : Groups) : ∀ r ∈ blocked gs,r.Nodup := by
  intro r used
  rcases List.mem_append.mp used with coreRow | last
  · rcases List.mem_cons.mp coreRow with rfl | tail
    · exact List.nodup_singleton _
    · obtain ⟨i,_,present⟩ := List.mem_flatMap.mp tail
      rcases List.mem_append.mp present with fromGroup | fromStep
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp fromGroup
        simp [implication,input,gate,opposite]
      · obtain rfl := List.mem_singleton.mp fromStep
        simp [step,gate,chainLit,opposite,Prod.mk.injEq]
  · obtain rfl := List.mem_singleton.mp last
    exact List.nodup_singleton _

theorem blocked_width (gs : Groups) : ∀ r ∈ blocked gs,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with inside | last
  · rcases List.mem_cons.mp inside with rfl | tail
    · decide
    · obtain ⟨i,_,present⟩ := List.mem_flatMap.mp tail
      rcases List.mem_append.mp present with fromGroup | fromStep
      · obtain ⟨u,_,rfl⟩ := List.mem_map.mp fromGroup
        simp [implication]
      · obtain rfl := List.mem_singleton.mp fromStep
        simp [step]
  · obtain rfl := List.mem_singleton.mp last
    simp

theorem unblocked_satisfiable (gs : Groups) : (core gs).Satisfiable :=
  ⟨model gs [],model_core gs []⟩

theorem scan_exact {gs : Groups} {pins : Clause Nat} (geometry : external pins)
    (distinct : (pins.map Prod.fst).Nodup) : Probe.scan 0 ((blocked gs).restrictList pins) = check gs pins := by
  cases wants : check gs pins
  · apply Bool.eq_false_iff.mpr
    intro refutes
    exact Probe.scan_sound refutes ((CNF.satisfiable_restrictList_iff _ distinct).mpr
      ⟨model gs pins,model_pins geometry,model_blocked wants⟩)
  · apply clash_implies_scan (blocked_unique gs) distinct
    have full : Derives (blocked gs) pins (chainLit gs.length) :=
      prefix_derives (fun _ h => List.mem_append_left _ h) le_rfl (by simpa using wants)
    have barred : Derives (blocked gs) pins (opposite (chainLit gs.length)) :=
      .row (r := [opposite (chainLit gs.length)]) (List.mem_append_right _ (by simp)) (by simp) (by simp)
    exact .inr ⟨_,full,barred⟩

theorem row_count (gs : Groups) : (blocked gs).length = 2+gs.length+(gs.map List.length).sum := by
  have counted (todo : List Nat) (all : ∀ i ∈ todo,i < gs.length) :
      (todo.flatMap fun i => gateRows i (groupAt gs i) ++ [step i]).length =
        todo.length + (todo.map fun i => (groupAt gs i).length).sum := by
    induction todo with
    | nil => simp
    | cons i rest ih =>
      rw [List.flatMap_cons,List.length_append,ih (fun j hj => all j (List.mem_cons_of_mem _ hj))]
      simp only [List.length_append,gateRows,List.length_map,List.length_cons,List.length_nil,List.map_cons,List.sum_cons]
      omega
  have atRange : ((List.range gs.length).map (groupAt gs)) = gs := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [groupAt,hj]
  have sumSame : ((List.range gs.length).map (fun i => (groupAt gs i).length)).sum = (gs.map List.length).sum := by
    simpa only [List.map_map,Function.comp_def] using congrArg (fun g : Groups => (g.map List.length).sum) atRange
  simp only [blocked,core,List.length_append,List.length_cons,List.length_nil]
  rw [counted _ (fun _ h => List.mem_range.mp h),List.length_range,sumSame]
  omega

end CanonicalResidual.Probe.SharedSeedConsequences.Grouped
