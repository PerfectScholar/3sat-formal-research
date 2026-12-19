import ModThreeMixedCoordinateMasksNative
import ModThreePairMasksBucketSweepNative
import ResidualBinaryBankHullNative

/-! Keep the two literal readings separate until their union can be
certified as a binary CNF on the already prepared coordinates. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Split

open Cslib.Logic.PL
open PairMasks (bit seed available rowsFor)
open CoordinateMasks (active coordinates)
open Signatures (Trace trace prepare prepare_exact)

set_option maxHeartbeats 11500000
set_option maxRecDepth 23000

def fetch (base : System) (l : Literal Nat) : Row := base.getD l.1 ⟨[],0⟩

def demand (r : Row) (s : Bool) : Row := ⟨r.coeffs,r.rhs + if s then 1 else 2⟩

def guard (base : System) (c : Clause Nat) : CNF Nat :=
  c.flatMap (fun l => rowsFor (fetch base l))

def banks (base : System) (c : Clause Nat) : BinaryBankHull.Banks :=
  let checks := guard base c
  c.map (fun l => checks ++ rowsFor (demand (fetch base l) l.2))

def ready (base : System) (c : Clause Nat) : Bool :=
  Decidable.decide (c.length ≤ 2) &&
    c.all (fun l => Decidable.decide (l.1 < base.length) && available (fetch base l))

def plan (base : System) (c : Clause Nat) : Option (CNF Nat) :=
  if ready base c then BinaryBankHull.summary (banks base c) else none

private theorem ready_parts {base : System} {c : Clause Nat} (ok : ready base c = true) :
    c.length ≤ 2 ∧ ∀ l ∈ c,l.1 < base.length ∧ available (fetch base l) = true := by
  simpa only [ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using ok

private theorem demanded_length (r : Row) (s : Bool) : (demand r s).coeffs.length = r.coeffs.length := rfl

private theorem available_demand (r : Row) (s : Bool) :
    available (demand r s) = available r := rfl

private theorem fetch_mem {base : System} {l : Literal Nat} (fits : l.1 < base.length) :
    fetch base l ∈ base := by
  rw [fetch,List.getD_eq_getElem _ _ fits]
  exact List.getElem_mem fits

private theorem fetch_default {base : System} {n : Nat} {l : Literal Nat} (fits : l.1 < base.length) :
    base.getD l.1 (zero n) = fetch base l := by
  rw [fetch,List.getD_eq_getElem _ _ fits,List.getD_eq_getElem _ _ fits]

private theorem shifted (r : Row) (s : Bool) (a : List F) :
    value (demand r s) a = value r a - (if s then 1 else 2) := by
  simp only [demand,value]
  ring

private theorem signal : ∀ (x : F) (s : Bool),x ≠ 2 →
    (x - (if s then 1 else 2) ≠ 2 ↔ x = bit s) := by
  decide +kernel

private theorem rows_scope {n : Nat} {r : Row} (w : r.coeffs.length = n) {c : Clause Nat}
    (hc : c ∈ rowsFor r) {l : Literal Nat} (hl : l ∈ c) : l.1 < n := by
  cases h : active r.coeffs 0 with
  | nil =>
    simp only [rowsFor,h,PairMasks.constantRows] at hc
    split at hc <;> simp_all
  | cons u us =>
    cases us with
    | nil =>
      simp only [rowsFor,h,PairMasks.unaryRows] at hc
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
      obtain rfl := List.mem_singleton.mp hl
      exact PairMasks.active_lt w (by simp [h])
    | cons v rest =>
      cases rest with
      | nil =>
        simp only [rowsFor,h,PairMasks.binaryRows] at hc
        obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with rfl | rfl
        · exact PairMasks.active_lt w (by simp [h])
        · exact PairMasks.active_lt w (by simp [h])
      | cons j js => simp [rowsFor,h] at hc

theorem banks_width (base : System) (c : Clause Nat) :
    ∀ f ∈ banks base c,∀ r ∈ f,r.length ≤ 2 := by
  intro f hf r hr
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hf
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨m,_,used⟩ := List.mem_flatMap.mp h
    exact PairMasks.rowsFor_width (fetch base m) r used
  · exact PairMasks.rowsFor_width (demand (fetch base l) l.2) r h

theorem banks_names {n : Nat} {base : System} {c : Clause Nat}
    (size : Width n base) (ok : ready base c = true) {v : Nat}
    (has : v ∈ BinaryBankHull.names (banks base c)) : v < n := by
  have boundaries := (ready_parts ok).2
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp has)
  obtain ⟨f,hf,inside⟩ := List.mem_flatten.mp hr
  obtain ⟨l,hc,rfl⟩ := List.mem_map.mp hf
  rcases List.mem_append.mp inside with guardUse | wantedUse
  · obtain ⟨m,hm,used⟩ := List.mem_flatMap.mp guardUse
    exact rows_scope (size _ (fetch_mem (boundaries m hm).1)) used hl
  · exact rows_scope ((demanded_length _ _).trans (size _ (fetch_mem (boundaries l hc).1))) wantedUse hl

private theorem plan_width_scope {n : Nat} {base : System} {c : Clause Nat} {out : CNF Nat}
    (size : Width n base) (hit : plan base c = some out) :
    ∀ r ∈ out,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 < n := by
  unfold plan at hit
  split at hit
  · rename_i ok
    have outIs : out = BinaryBankHull.compact (BinaryBankHull.hull (banks base c)) := by
      unfold BinaryBankHull.summary at hit
      split at hit
      · exact (Option.some.inj hit).symm
      · contradiction
    intro r hr
    have hull : r ∈ BinaryBankHull.hull (banks base c) :=
      (BinaryBankHull.compact_sublist _).subset (outIs ▸ hr)
    have inCatalogue := BinaryBankHull.mem_catalogue.mp (List.mem_filter.mp hull).1
    exact ⟨inCatalogue.1,fun _ hl => banks_names size ok (inCatalogue.2 _ hl)⟩
  · contradiction

private theorem banks_values {n : Nat} {base : System} {c : Clause Nat}
    (w : Width n base) (ok : ready base c = true) (a : Nat → Bool) :
    BinaryBankHull.Models (banks base c) a ↔
      (∀ l ∈ c,value (fetch base l) (seed n a) ≠ 2) ∧
        ∃ l ∈ c,value (fetch base l) (seed n a) = bit l.2 := by
  let s := seed n a
  have parts := (ready_parts ok).2
  have guardOk : (guard base c).eval a = true ↔ ∀ l ∈ c,value (fetch base l) s ≠ 2 := by
    rw [guard,CNF.eval_flatMap_eq_true_iff]
    exact forall₂_congr fun l hl =>
      PairMasks.rowsFor_eval (w _ (fetch_mem (parts l hl).1)) (parts l hl).2 a
  have wanted (l : Literal Nat) (hl : l ∈ c) (valid : value (fetch base l) s ≠ 2) :
      (rowsFor (demand (fetch base l) l.2)).eval a = true ↔ value (fetch base l) s = bit l.2 := by
    have width : (demand (fetch base l) l.2).coeffs.length = n :=
      (demanded_length ..).trans (w _ (fetch_mem (parts l hl).1))
    rw [PairMasks.rowsFor_eval width ((available_demand ..).trans (parts l hl).2),
      shifted]
    exact signal _ _ valid
  constructor
  · rintro ⟨f,found,y⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp found
    rw [CNF.eval_append,Bool.and_eq_true] at y
    have g := guardOk.mp y.1
    exact ⟨g,l,hl,(wanted l hl (g l hl)).mp y.2⟩
  · rintro ⟨valid,l,hl,eq⟩
    refine ⟨_,List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨guardOk.mpr valid,(wanted l hl (valid l hl)).mpr eq⟩

private theorem single_signal : ∀ (x : F) (s : Bool),x ≠ 2 →
    ((if s then x else 1-x) - 1 ≠ 2 ↔ x = bit s) := by decide +kernel

private theorem double_signal : ∀ (x y : F) (s t : Bool),x ≠ 2 → y ≠ 2 →
    ((if s then x else 1-x) + (if t then y else 1-y) - 1 ≠ 2 ↔ x = bit s ∨ y = bit t) := by
  decide +kernel

private theorem original_clause {n : Nat} {base : System} {c : Clause Nat}
    (w : Width n base) (ok : ready base c = true) (a : Nat → Bool)
    (guarded : ∀ l ∈ c,value (fetch base l) (seed n a) ≠ 2) :
    value (clause n base c) (seed n a) ≠ 2 ↔
      ∃ l ∈ c,value (fetch base l) (seed n a) = bit l.2 := by
  obtain ⟨small,parts⟩ := ready_parts ok
  rw [clause_value w _ small]
  have reads :
      (c.map fun l =>
        (if l.2 then value (base.getD l.1 (zero n)) (seed n a)
          else 1 - value (base.getD l.1 (zero n)) (seed n a))) =
      c.map (fun l =>
        if l.2 then value (fetch base l) (seed n a) else 1 - value (fetch base l) (seed n a)) := by
    apply List.map_congr_left
    intro l hl
    rw [fetch_default ((parts l hl).1)]
  change (c.map (fun l =>
      if l.2 then value (base.getD l.1 (zero n)) (seed n a)
        else 1 - value (base.getD l.1 (zero n)) (seed n a))).sum - 1 ≠ 2 ↔ _
  rw [reads]
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨t,ts⟩⟩⟩
  · change (0 : F) - 1 ≠ 2 ↔ ∃ l ∈ ([] : Clause Nat),_
    have z : (0 : F)-1 = 2 := by decide +kernel
    simp [z]
  · simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.mem_cons,List.not_mem_nil,or_false,exists_eq_left] using
      single_signal (value (fetch base l) (seed n a)) l.2 (guarded l List.mem_cons_self)
  · have aok := guarded l List.mem_cons_self
    have bok := guarded r (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left] using
      double_signal (value (fetch base l) (seed n a)) (value (fetch base r) (seed n a))
        l.2 r.2 aok bok
  · simp at small

theorem banks_exact {n : Nat} {base : System} {c : Clause Nat}
    (w : Width n base) (ok : ready base c = true) (a : Nat → Bool)
    (coordinateGuard : ∀ r ∈ base,value r (seed n a) ≠ 2) :
    BinaryBankHull.Models (banks base c) a ↔ value (clause n base c) (seed n a) ≠ 2 := by
  have localGuard (l : Literal Nat) (hl : l ∈ c) :=
    coordinateGuard (fetch base l) (fetch_mem ((ready_parts ok).2 l hl).1)
  rw [banks_values w ok,original_clause w ok a localGuard]
  exact and_iff_right localGuard

theorem banks_size {base : System} {c : Clause Nat} (ok : ready base c = true) :
    (banks base c).length ≤ 4 := by
  simp only [banks,List.length_map]
  exact (ready_parts ok).1.trans (by decide)

theorem plan_exact {n : Nat} {base : System} {c : Clause Nat} {out : CNF Nat}
    (w : Width n base) (hit : plan base c = some out) (a : Nat → Bool)
    (coordinateGuard : ∀ r ∈ base,value r (seed n a) ≠ 2) :
    out.eval a = true ↔ value (clause n base c) (seed n a) ≠ 2 := by
  unfold plan at hit
  split at hit
  · rename_i readyCase
    exact (BinaryBankHull.summary_exact (banks_size readyCase) (banks_width base c) hit).2.1 a |>.trans
      (banks_exact w readyCase a coordinateGuard)
  · contradiction

theorem plan_refusal_exact {base : System} {c : Clause Nat} (ok : ready base c = true) :
    plan base c = none ↔
      ¬ ∃ g : CNF Nat,(∀ d ∈ g,d.length ≤ 2) ∧ ∀ a : Nat → Bool,
        GuardedCoreProjection.Projects g (BinaryBankHull.names (banks base c)) a ↔
          BinaryBankHull.Models (banks base c) a := by
  have size : (banks base c).length ≤ 4 := by
    simp only [banks,List.length_map]
    exact (ready_parts ok).1.trans (by decide)
  rw [← BinaryBankHull.summary_iff size (banks_width base c)]
  cases h : BinaryBankHull.summary (banks base c) <;> simp [plan,ok,h]

def compile (n : Nat) (base : System) (c : Clause Nat) : System :=
  (plan base c).elim [clause n base c] (fun f => f.map (PairMasks.Bucket.Sweep.row n))

def forms (n : Nat) (base : System) (f : CNF Nat) : System :=
  base ++ f.flatMap (compile n base)

theorem forms_width (n : Nat) (sys : System) (f : CNF Nat) :
    Width n (forms n (coordinates n (trace n sys)) f) := by
  let base := coordinates n (trace n sys)
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact PairMasks.coordinate_width n sys r h
  · obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp h
    change r ∈ compile n base c at used
    cases found : plan base c with
    | none =>
      simp [compile,found] at used
      subst r
      exact ModThreeDense.MixedMasks.forms_width n sys f _
        (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    | some out =>
      have inMap : r ∈ out.map (PairMasks.Bucket.Sweep.row n) := by simpa [compile,found] using used
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp inMap
      exact PairMasks.Bucket.Sweep.row_width n d

theorem forms_exact {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) (a : Nat → Bool) :
    (∀ r ∈ forms n base f,value r (seed n a) ≠ 2) ↔
      ∀ r ∈ base ++ f.map (clause n base),value r (seed n a) ≠ 2 := by
  simp only [forms,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_map]
  apply and_congr_right
  intro guards
  apply forall₂_congr
  intro c _
  cases found : plan base c with
  | none => simp [compile,found]
  | some out =>
    have hh := plan_width_scope w found
    simp only [compile,found,Option.elim_some,List.forall_mem_map]
    rw [← plan_exact w found a guards,CNF.eval_eq_true_iff]
    exact forall₂_congr fun d hd => PairMasks.Bucket.Sweep.row_exact (hh d hd).2 (hh d hd).1 a

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  let base := coordinates n ps
  (PairMasks.Contract.verdict n (forms n base f)).orElse fun _ =>
    PairMasks.Contract.verdict n (base ++ f.map (clause n base))

def solve (q : Problem) : Option Bool :=
  if ModThreeDense.checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false) (fun ps => verdict q.1.width ps q.2)
  else none

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  dsimp only at hit
  cases better : PairMasks.Contract.verdict n (forms n (coordinates n (trace n sys)) f) with
  | none =>
    exact PairMasks.Contract.verdict_exact (ModThreeDense.MixedMasks.forms_width n sys f)
      (by simpa only [better,Option.orElse_none,ModThreeDense.MixedMasks.forms] using hit)
  | some v =>
    have eq : v = b := by simpa [better] using hit
    subst b
    exact (PairMasks.Contract.verdict_exact (forms_width n sys f) better).trans
      (exists_congr (forms_exact (PairMasks.coordinate_width n sys) f))

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) :
    b = true ↔ Sat q := by
  unfold solve at hit
  split at hit
  · rename_i good
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp good
    have width : Width q.1.width q.1.rows := by
      simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using hw
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((ModThreeDense.decide_exact q.1).mp possible).2
      have actual : verdict q.1.width (trace q.1.width q.1.rows) q.2 = some b := by
        simpa [possible] using hit
      exact (verdict_exact actual).trans
        (ModThreeDense.MixedMasks.forms_exact width feasible ((checkSide_exact _ _).mp hs))
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((ModThreeDense.decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

end CanonicalResidual.ModThreeDense.MixedMasks.Split
