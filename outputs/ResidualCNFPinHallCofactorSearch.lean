import ResidualCNFPinHallCofactorKeys
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! A SAT key licenses all its subsets, and an UNSAT key licenses all its supersets. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (Fits)

abbrev Entry := Key × (Bool × Option Bool)
abbrev Work := CNF Nat × List Key
abbrev Indexed := Clause Nat × Option Key
abbrev Queries := Ready × (CNF Nat × List Indexed)

def keySubset (p : Key × Key) : Bool := p.1.all p.2.contains

theorem keySubset_exact (p : Key × Key) : keySubset p = true ↔ p.1 ⊆ p.2 := by
  simp only [keySubset,List.all_eq_true,List.contains_iff_mem]
  exact Iff.rfl

def applicable (p : Key × Entry) : Bool :=
  match p.2.2.2 with
  | none => false
  | some true => keySubset (p.1,p.2.1)
  | some false => keySubset (p.2.1,p.1)

def reuseAnswer (p : List Entry × Key) : Option Bool :=
  match p.1.find? (fun row => applicable (p.2,row)) with
  | none => none
  | some row => row.2.2

def narrow (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def solveDecoded (f : CNF Nat) : Option Bool :=
  if narrow f then some (TwoSAT.solve f) else decideSmall f

theorem solveDecoded_exact {f : CNF Nat} {b : Bool} (hit : solveDecoded f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases thin : narrow f = true
  · have width : ∀ r ∈ f, r.length ≤ 2 := by simpa [narrow,List.all_eq_true] using thin
    have answer : TwoSAT.solve f = b := by simpa only [solveDecoded,ite_eq_left thin,
      Option.some.injEq] using hit
    rw [← answer,TwoSAT.solve_eq_true_iff,and_iff_right width]
  · exact decideSmall_exact (by simpa only [solveDecoded,ite_eq_right thin] using hit)

def record (p : (Work × List Entry) × Key) : List Entry :=
  let history := p.1.2
  match reuseAnswer (history,p.2) with
  | some v => (p.2,(false,some v)) :: history
  | none => (p.2,(true,solveDecoded (decode (p.1.1.1,p.2)))) :: history

def distinctKeys (qs : List Indexed) : List Key :=
  ((qs.filter fun r => r.2.isSome).map fun r => r.2.getD []).dedup

def evaluate (w : Work) : List Entry :=
  w.2.foldl (fun h k => record ((w,h),k)) []

def classify (r : Ready × List (Clause Nat)) : Queries :=
  let book := prepareBook r.1
  let cases := r.2.map fun pins =>
    (pins,if permits (r.1.1,pins) then some (signature (book,pins)) else none)
  (r.1,(book.1,cases))

def answerCase (q : (Ready × List Entry) × Indexed) : Option Bool :=
  match q.2.2 with
  | none => solveCriticalOn (q.1.1,q.2.1)
  | some k =>
    match reuseAnswer (q.1.2,k) with
    | none => solveCriticalOn (q.1.1,q.2.1)
    | some v => some v

def useTable (qs : Queries) : List (Option Bool) :=
  let table := evaluate (qs.2.1,distinctKeys qs.2.2)
  qs.2.2.map fun req => answerCase ((qs.1,table),req)

def batchShared (b : CriticalBatch) : List (Option Bool) :=
  useTable (classify (prepareCritical b))

def ValidEntries (bodies : CNF Nat) (history : List Entry) : Prop :=
  ∀ e ∈ history, ∀ v, e.2.2 = some v → (v = true ↔ (decode (bodies,e.1)).Satisfiable)

theorem reuseAnswer_exact {bodies : CNF Nat} {history : List Entry} (sound : ValidEntries bodies history)
    {k : Key} {v : Bool} (hit : reuseAnswer (history,k) = some v) :
    v = true ↔ (decode (bodies,k)).Satisfiable := by
  cases found : history.find? (fun e => applicable (k,e)) with
  | none => simp [reuseAnswer,found] at hit
  | some row =>
    have inHistory := List.mem_of_find?_eq_some found
    have fits := List.find?_some found
    have reported : row.2.2 = some v := by simpa [reuseAnswer,found] using hit
    have known := sound row inHistory v reported
    cases v with
    | false =>
      have sub : row.1 ⊆ k := (keySubset_exact _).mp (by simpa [applicable,reported] using fits)
      exact ⟨fun h => by contradiction,fun h => known.mpr (decode_sat_of_subset _ sub h)⟩
    | true =>
      have sub : k ⊆ row.1 := (keySubset_exact _).mp (by simpa [applicable,reported] using fits)
      exact ⟨fun h => decode_sat_of_subset _ sub (known.mp h),fun _ => rfl⟩

theorem record_valid (w : Work) (history : List Entry) (k : Key) (valid : ValidEntries w.1 history) :
    ValidEntries w.1 (record ((w,history),k)) := by
  intro row used v equals
  cases found : reuseAnswer (history,k) with
  | none =>
    rcases List.mem_cons.mp (show row ∈ (k,(true,solveDecoded (decode (w.1,k)))) :: history by
      simpa only [record,found] using used) with rfl | fromHistory
    · exact solveDecoded_exact equals
    · exact valid row fromHistory v equals
  | some prior =>
    rcases List.mem_cons.mp (show row ∈ (k,(false,some prior)) :: history by
      simpa only [record,found] using used) with rfl | fromHistory
    · change some prior = some v at equals
      cases Option.some.inj equals
      exact reuseAnswer_exact valid found
    · exact valid row fromHistory v equals

theorem evaluate_valid (w : Work) : ValidEntries w.1 (evaluate w) := by
  have loop (keys : List Key) (history : List Entry) (valid : ValidEntries w.1 history) :
      ValidEntries w.1 (keys.foldl (fun h k => record ((w,h),k)) history) := by
    induction keys generalizing history with
    | nil => exact valid
    | cons k rest ih => exact ih _ (record_valid _ _ _ valid)
  exact loop w.2 [] (by simp [ValidEntries])

theorem record_keys (w : Work) (h : List Entry) (k : Key) :
    (record ((w,h),k)).map Prod.fst = k :: h.map Prod.fst := by
  unfold record
  dsimp only
  cases reuseAnswer (h,k) <;> rfl

theorem evaluate_keys (w : Work) : (evaluate w).map Prod.fst = w.2.reverse := by
  have loop (keys : List Key) (history : List Entry) :
      (keys.foldl (fun h k => record ((w,h),k)) history).map Prod.fst =
        keys.reverse ++ history.map Prod.fst := by
    induction keys generalizing history with
    | nil => simp
    | cons k rest ih =>
      rw [List.foldl_cons,ih,record_keys,List.reverse_cons,List.append_assoc]
      rfl
  simpa [evaluate] using loop w.2 []

theorem indexed_result {p : Problem} {pins : Clause Nat} {history : List Entry} {v : Bool}
    (sound : ValidEntries (prepareBook (p.2,trim p)).1 history)
    (hit : answerCase (((p.2,trim p),history),
      (pins,if permits (p.2,pins) then some (signature (prepareBook (p.2,trim p),pins)) else none))
        = some v) :
    within (p.2,pins) = true ∧ (v = true ↔ ∃ a, p.1.eval a = true ∧ Fits a pins) := by
  by_cases allowed : permits (p.2,pins) = true
  · simp only [ite_eq_left allowed,answerCase] at hit
    cases cached : reuseAnswer (history,signature (prepareBook (p.2,trim p),pins)) with
    | none => exact solveCriticalOn_exact (by simpa only [cached] using hit)
    | some value =>
      have equal : value = v := by simpa only [cached,Option.some.injEq] using hit
      subst v
      have covered := ((permits_exact _).mp allowed).1
      have lifted : (∃ a, (trim p).eval a = true ∧ Fits a pins) ↔
          (trim p ++ pinRows pins : CNF Nat).Satisfiable := by
        simp only [CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,pinRows_exact]
      exact ⟨covered,(reuseAnswer_exact sound cached).trans
        ((decoded_sat (p.2,trim p) pins allowed).trans (lifted.trans (prepared_exact p pins covered)))⟩
  · exact solveCriticalOn_exact (by simpa only [ite_eq_right allowed,answerCase] using hit)

theorem batchShared_reply {b : CriticalBatch} {n : Nat} {ans : Bool}
    (hit : (batchShared b)[n]? = some (some ans)) :
    ∃ pins, b.2[n]? = some pins ∧ within (b.1.1.2 ++ b.1.2,pins) = true ∧
      (ans = true ↔ ∃ a, b.1.1.1.eval a = true ∧ Fits a pins) := by
  let p : Problem := (b.1.1.1,b.1.1.2 ++ b.1.2)
  let ready : Ready := (p.2,trim p)
  let qs := classify (ready,b.2)
  let history := evaluate (qs.2.1,distinctKeys qs.2.2)
  have good : ValidEntries (prepareBook ready).1 history := evaluate_valid _
  rw [batchShared,prepareCritical_exact] at hit
  change (qs.2.2.map fun req => answerCase ((ready,history),req))[n]? = some (some ans) at hit
  dsimp only [qs,classify] at hit
  rw [List.getElem?_map,List.getElem?_map] at hit
  cases req : b.2[n]? with
  | none => simp [req] at hit
  | some pins =>
    have reply : answerCase ((ready,history),
        (pins,if permits (ready.1,pins) then some (signature (prepareBook ready,pins)) else none)) =
        some ans := by simpa only [req,Option.map_some,Option.some.injEq] using hit
    exact ⟨pins,rfl,indexed_result (p := p) good reply⟩

#print axioms solveDecoded_exact
#print axioms reuseAnswer_exact
#print axioms evaluate_keys
#print axioms batchShared_reply

end CanonicalResidual.CNFPinHall.CofactorKeys
