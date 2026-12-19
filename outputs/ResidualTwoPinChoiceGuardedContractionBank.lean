import ResidualTwoPinChoiceGuardedContraction

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (sameClauses sameClauses_eval)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

def fullRows (g : Gated) : CNF Nat := gadgetRows g.1 g.2

def visibleRow (g : Gated) : Clause Nat := guard g.1 ++ clause g.2

def visible (ctx : CNF Nat) (gs : List Gated) : CNF Nat := ctx ++ gs.map visibleRow

def hiddenHead (g : Gated) : Nat := g.2.1.1

def hiddenTail (g : Gated) : Nat := g.2.1.2

def clean (ctx : CNF Nat) (gs : List Gated) : Bool :=
  let hh := gs.map hiddenHead
  let tt := gs.map hiddenTail
  decide hh.Nodup && (decide tt.Nodup &&
    (separated hh tt && separated (hh ++ tt) (visible ctx gs).vars))

theorem clean_exact (ctx : CNF Nat) (gs : List Gated) :
    clean ctx gs = true ↔ (gs.map hiddenHead).Nodup ∧ (gs.map hiddenTail).Nodup ∧
      (∀ n ∈ gs.map hiddenHead,n ∉ gs.map hiddenTail) ∧
      ∀ n ∈ gs.map hiddenHead ++ gs.map hiddenTail,n ∉ (visible ctx gs).vars := by
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq,separated_exact]

def original (ctx : CNF Nat) (gs : List Gated) : CNF Nat := ctx ++ gs.flatMap fullRows

def projectedRows (pins : Pins) (g : Gated) : CNF Nat :=
  emit g (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g))

def contract (ctx : CNF Nat) (gs : List Gated) (pins : Pins) : CNF Nat :=
  (ctx ++ unitRows pins) ++ gs.flatMap (projectedRows pins)

theorem contract_width {ctx : CNF Nat} (width : ∀ r ∈ ctx,r.length ≤ 5)
    (gs : List Gated) (pins : Pins) : ∀ r ∈ contract ctx gs pins,r.length ≤ 5 := by
  intro r used
  rcases List.mem_append.mp used with before | emitted
  · rcases List.mem_append.mp before with here | pin
    · exact width r here
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp pin
      change 1 ≤ 5
      decide
  · obtain ⟨g,_,locally⟩ := List.mem_flatMap.mp emitted
    exact emit_width g _ _ r locally

theorem unpinned_rows (ctx : CNF Nat) (gs : List Gated) :
    contract ctx gs [] = ctx ++ gs.map visibleRow := by
  have one g : projectedRows [] g = [visibleRow g] := rfl
  simp only [contract,unitRows,List.map_nil,List.append_nil]
  congr 1
  induction gs with
  | nil => rfl
  | cons g rest ih => simp only [List.flatMap_cons,one,List.singleton_append,List.map_cons,ih]

private theorem emitted_in_visible (g : Gated) (h t : Option Bool) :
    ∀ r ∈ emit g h t, ∀ l ∈ r,l ∈ visibleRow g := by
  rcases h with _ | (_ | _) <;> rcases t with _ | (_ | _) <;>
    simp [emit,visibleRow,guard,clause,suffix] <;> aesop

theorem private_name_only_in_units {ctx : CNF Nat} {gs : List Gated} (valid : clean ctx gs = true)
    (pins : Pins) {n : Nat} (hidden : n ∈ gs.map hiddenHead ++ gs.map hiddenTail)
    (used : n ∈ (contract ctx gs pins).vars) : ∃ b : Bool,(n,b) ∈ pins := by
  have absent := ((clean_exact ..).mp valid).2.2.2 n hidden
  obtain ⟨r,whereSeen,b,member⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp whereSeen with before | projected
  · rcases List.mem_append.mp before with inCtx | inUnits
    · exact (absent (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ inCtx,b,member⟩)).elim
    · obtain ⟨l,inPins,rfl⟩ := List.mem_map.mp inUnits
      obtain rfl := List.mem_singleton.mp member
      exact ⟨b,inPins⟩
  · obtain ⟨g,gUsed,emitted⟩ := List.mem_flatMap.mp projected
    have allowed := emitted_in_visible g _ _ r emitted _ member
    exact (absent (CNF.mem_vars.mpr
      ⟨visibleRow g,List.mem_append_right _ (List.mem_map.mpr ⟨g,gUsed,rfl⟩),b,allowed⟩)).elim

def restore (gs : List Gated) (pins : Pins) (a : Assignment) : Assignment := fun n =>
  match gs.find? (fun g => hiddenHead g == n) with
  | some g => headChoice (active g.1 a) (lookup pins n)
  | none =>
    match gs.find? (fun g => hiddenTail g == n) with
    | some g => tailChoice (active g.1 a) (g.2.2.1.eval a)
        (lookup pins (hiddenHead g)) (lookup pins n)
    | none => a n

private theorem no_find (gs : List Gated) (key : Gated → Nat) {n : Nat}
    (absent : n ∉ gs.map key) : gs.find? (fun g => key g == n) = none :=
  List.find?_eq_none.mpr (fun g used good => absent (List.mem_map.mpr ⟨g,used,beq_iff_eq.mp good⟩))

private theorem found_unique {gs : List Gated} (key : Gated → Nat)
    (unique : (gs.map key).Nodup) {g : Gated} (used : g ∈ gs) :
    gs.find? (fun k => key k == key g) = some g := by
  induction gs with
  | nil => simp at used
  | cons first rest ih =>
    have data := List.nodup_cons.mp unique
    change (first :: rest).find? (fun k => key k == key g) = some g
    rcases List.mem_cons.mp used with eq | later
    · subst first
      simp
    · have different : key first ≠ key g := fun eq =>
        data.1 (List.mem_map.mpr ⟨g,later,eq.symm⟩)
      simp only [List.find?_cons,beq_eq_false_iff_ne.mpr different]
      exact ih data.2 later

theorem restore_keeps_visible {ctx : CNF Nat} {gs : List Gated} (valid : clean ctx gs = true)
    (pins : Pins) (a : Assignment) {n : Nat} (used : n ∈ (visible ctx gs).vars) :
    restore gs pins a n = a n := by
  have away := ((clean_exact ..).mp valid).2.2.2
  rw [restore,no_find gs hiddenHead (fun h => away n (List.mem_append_left _ h) used),
    no_find gs hiddenTail (fun h => away n (List.mem_append_right _ h) used)]

theorem restore_keeps_pins (gs : List Gated) {pins : Pins} {a : Assignment}
    (fit : (unitRows pins).eval a = true) : (unitRows pins).eval (restore gs pins a) = true := by
  apply (unitRows_exact _ _).mpr
  intro l used
  have bit := lookup_eq_some_of_mem fit used
  unfold restore
  cases gs.find? (fun g => hiddenHead g == l.1) with
  | some g => simp only [headChoice,bit,Option.getD_some]
  | none =>
    cases gs.find? (fun g => hiddenTail g == l.1) with
    | some g => simp only [tailChoice,bit,Option.getD_some]
    | none => exact (unitRows_exact _ _).mp fit _ used

private theorem context_agree {ctx : CNF Nat} {gs : List Gated} (valid : clean ctx gs = true)
    (pins : Pins) (a : Assignment) :
    ctx.eval (restore gs pins a) = ctx.eval a := by
  apply CNF.eval_congr
  intro n used
  obtain ⟨r,inCtx,b,member⟩ := CNF.mem_vars.mp used
  exact restore_keeps_visible valid pins a
    (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ inCtx,b,member⟩)

theorem restores_gadget {ctx : CNF Nat} {gs : List Gated} (valid : clean ctx gs = true)
    (pins : Pins) {a : Assignment} {g : Gated} (used : g ∈ gs)
    (fit : (projectedRows pins g).eval a = true) :
    (fullRows g).eval (restore gs pins a) = true := by
  let w := restore gs pins a
  have data := (clean_exact ..).mp valid
  have head : w (hiddenHead g) = headChoice (active g.1 a) (lookup pins (hiddenHead g)) := by
    simp only [w,restore,found_unique hiddenHead data.1 used]
  have tail : w (hiddenTail g) = tailChoice (active g.1 a) (g.2.2.1.eval a)
      (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g)) := by
    have apart : hiddenTail g ∉ gs.map hiddenHead := fun h =>
      data.2.2.1 _ h (List.mem_map.mpr ⟨g,used,rfl⟩)
    simp only [w,restore,no_find gs hiddenHead apart,found_unique hiddenTail data.2.1 used]
  have kept (l : Literal Nat) (locally : l ∈ visibleRow g) : w l.1 = a l.1 :=
    restore_keeps_visible valid pins a (CNF.mem_vars.mpr
      ⟨visibleRow g,List.mem_append_right _ (List.mem_map.mpr ⟨g,used,rfl⟩),l.2,locally⟩)
  have left : w g.1.1 = a g.1.1 := kept (g.1.1,false) (by simp [visibleRow,guard])
  have right : w g.1.2 = a g.1.2 := kept (g.1.2,false) (by simp [visibleRow,guard])
  have first : g.2.2.1.eval w = g.2.2.1.eval a := by
    unfold Literal.eval
    rw [kept _ (by simp [visibleRow,clause])]
  have last : (suffix g.2).eval w = (suffix g.2).eval a := by
    apply Clause.eval_congr
    intro l hl
    exact kept l (by simp [suffix] at hl; rcases hl with eq | eq <;> simp [eq,visibleRow,clause])
  have on : active g.1 w = active g.1 a := by simp only [active,left,right]
  change (gadgetRows g.1 g.2).eval w = true
  rw [chain_eval,on,first,last]
  change chainBit (active g.1 a) (g.2.2.1.eval a) ((suffix g.2).eval a)
    (w (hiddenHead g)) (w (hiddenTail g)) = true
  rw [head,tail]
  exact emit_choices g pins fit

private theorem eval_banks (ctx : CNF Nat) (gs : List Gated) (emitRows : Gated → CNF Nat)
    (a : Assignment) :
    (ctx ++ gs.flatMap emitRows).eval a = true ↔
      ctx.eval a = true ∧ ∀ g ∈ gs,(emitRows g).eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [CNF.eval_eq_true_iff]
  exact ⟨fun all g hg r hr => all _ (List.mem_flatMap.mpr ⟨g,hg,hr⟩),
    fun all r hr => let ⟨g,hg,here⟩ := List.mem_flatMap.mp hr; all g hg r here⟩

theorem contract_exact {ctx : CNF Nat} {gs : List Gated} (valid : clean ctx gs = true) (pins : Pins) :
    ((original ctx gs) ++ unitRows pins : CNF Nat).Satisfiable ↔
      (contract ctx gs pins).Satisfiable := by
  constructor
  · rintro ⟨a,fit⟩
    rw [CNF.eval_append,Bool.and_eq_true] at fit
    obtain ⟨model,fixed⟩ := fit
    have ⟨ctxGood,each⟩ := (eval_banks ctx gs fullRows a).mp model
    exact ⟨a,(eval_banks _ _ _ _).mpr
      ⟨by simp only [CNF.eval_append,ctxGood,fixed,Bool.and_self],
        fun g used => emit_from_chain g pins fixed (each g used)⟩⟩
  · rintro ⟨a,fit⟩
    obtain ⟨together,each⟩ := (eval_banks _ _ _ _).mp fit
    rw [CNF.eval_append,Bool.and_eq_true] at together
    have ctxGood := (context_agree valid pins a).trans together.1
    have all : (original ctx gs).eval (restore gs pins a) = true :=
      (eval_banks _ _ _ _).mpr ⟨ctxGood,fun g used => restores_gadget valid pins used (each g used)⟩
    exact ⟨restore gs pins a,by simp only [CNF.eval_append,all,restore_keeps_pins gs together.2,Bool.and_self]⟩

def readRegion (p : Pair × CNF Nat) : List Gated := (readPackets p).map fun k => (p.1,k)

def readBank (d : Layout) : List Gated :=
  let ps := d.1.2
  let jobs := subproblems d
  (readRegion (ps.1,jobs.1) ++ readRegion (ps.2.1,jobs.2.1)) ++ readRegion (ps.2.2,jobs.2.2)

def check (g ctx : CNF Nat) (gs : List Gated) : Bool :=
  clean ctx gs && sameClauses (g,original ctx gs)

abbrev Bank := CNF Nat × List Gated

def planLayout (g : CNF Nat) (d : Layout) : Option Bank :=
  let ctx := switchesOf d.1.2
  let gs := readBank d
  if check g ctx gs then some (ctx,gs) else none

def plan (g : CNF Nat) : Option Bank := (discover g).bind (planLayout g)

def prepare (q : CNF Nat × Pins) : Option (CNF Nat) :=
  (plan q.1).map fun bank => contract bank.1 bank.2 q.2

theorem plan_checked {g : CNF Nat} {bank : Bank} (found : plan g = some bank) :
    check g bank.1 bank.2 = true := by
  unfold plan at found
  cases layout : discover g with
  | none => simp [layout] at found
  | some d =>
    rw [layout,Option.bind_some] at found
    let ctx := switchesOf d.1.2
    let gs := readBank d
    change (if check g ctx gs then some (ctx,gs) else none) = some bank at found
    split at found
    · rename_i verified
      obtain rfl := Option.some.inj found
      exact verified
    · contradiction

theorem plan_exact {g : CNF Nat} {bank : Bank} (found : plan g = some bank) (pins : Pins) :
    (g ++ unitRows pins : CNF Nat).Satisfiable ↔ (contract bank.1 bank.2 pins).Satisfiable := by
  obtain ⟨safe,same⟩ := Bool.and_eq_true_iff.mp (plan_checked found)
  refine (exists_congr fun a => ?_).trans (contract_exact safe pins)
  simp only [CNF.eval_append,Bool.and_eq_true,sameClauses_eval same]

theorem prepare_exact {q : CNF Nat × Pins} {r : CNF Nat} (found : prepare q = some r) :
    (q.1 ++ unitRows q.2 : CNF Nat).Satisfiable ↔ r.Satisfiable := by
  unfold prepare at found
  cases selected : plan q.1 with
  | none => simp [selected] at found
  | some bank =>
    rw [selected,Option.map_some] at found
    obtain rfl := Option.some.inj found
    exact plan_exact selected q.2

def solveQuery (q : CNF Nat × Pins) : Option Bool := (prepare q).bind decideSource

theorem solveQuery_exact {q : CNF Nat × Pins} {b : Bool} (found : solveQuery q = some b) :
    b = true ↔ (q.1 ++ unitRows q.2 : CNF Nat).Satisfiable := by
  unfold solveQuery at found
  cases prepared : prepare q with
  | none => simp [prepared] at found
  | some r =>
    rw [prepared,Option.bind_some] at found
    exact (decideSource_exact found).trans (prepare_exact prepared).symm

def solveBatch (q : CNF Nat × List Pins) : Option (List (Option Bool)) :=
  (plan q.1).map fun bank => q.2.map fun pins => decideSource (contract bank.1 bank.2 pins)

theorem solveBatch_agrees {q : CNF Nat × List Pins} {answers : List (Option Bool)}
    (found : solveBatch q = some answers) :
    answers = q.2.map (fun pins => solveQuery (q.1,pins)) := by
  unfold solveBatch at found
  cases chosen : plan q.1 with
  | none => simp [chosen] at found
  | some bank =>
    rw [chosen,Option.map_some] at found
    obtain rfl := Option.some.inj found
    simp only [solveQuery,prepare,chosen,Option.map_some,Option.bind_some]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction
