import ResidualNAEQuadraticCliqueFiveSelect
import ResidualNAEQuadraticCliqueFourSelectEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 256
attribute [local irreducible] profile

def restrict (chosen rs : List Record) : List Record :=
  rs.map fun r => (if chosen.contains r then r.1 else none,r.2)

private theorem restrict_cons (chosen rs : List Record) (m : Option Profile) (ys : List Coupling) :
    restrict chosen ((m,ys)::rs) = (if chosen.contains (m,ys) then m else none,ys)::restrict chosen rs := rfl

private theorem restrict_profiles (chosen rs : List Record) :
    profiles (restrict chosen rs) = profiles (rs.filter chosen.contains) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨m,ys⟩
    rw [restrict_cons,List.filter_cons]
    cases chosen.contains (m,ys) with
    | false => simpa only [Bool.false_eq_true,ite_false,profiles,List.filterMap_cons] using ih
    | true =>
      cases m with
      | none => simpa only [ite_true,profiles,List.filterMap_cons] using ih
      | some m => simpa only [ite_true,profiles,List.filterMap_cons] using congrArg (List.cons m) ih

private theorem restrict_rows (chosen rs : List Record) :
    (retained (restrict chosen rs)).length + ((rs.filter chosen.contains).map covered).sum =
      (rs.map fun r => r.2.length).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨m,ys⟩
    rw [restrict_cons,List.filter_cons]
    cases chosen.contains (m,ys) with
    | false =>
      simp only [Bool.false_eq_true,ite_false,retained,List.flatMap_cons,Option.isSome_none,
        List.length_append,List.map_cons,List.sum_cons] at ih ⊢
      omega
    | true =>
      simp only [ite_true,List.map_cons,List.sum_cons]
      cases m <;> simp only [retained,List.flatMap_cons,covered,Option.isSome_none,Option.isSome_some,
        Bool.false_eq_true,ite_true,ite_false,List.length_append,List.length_nil] at ih ⊢ <;> omega

private theorem records_nodup (clauses : Nat) (p : Names) (xs : List Coupling) :
    (records clauses p xs).Nodup :=
  (PortPartition.pieces_nodup (portNames p) xs).map_on fun _ _ _ _ eq => congrArg Prod.snd eq

private theorem records_lengths (clauses : Nat) (p : Names) (xs : List Coupling) :
    ((records clauses p xs).map fun r => r.2.length).sum = xs.length := by
  have charge (ys : List Coupling) : (ys.map (fun _ => (1 : Nat))).sum = ys.length := by
    simp [List.map_const',List.sum_replicate]
  simpa only [records,recordsWith,pieces,List.map_map,Function.comp_def,charge] using
    PortPartition.sum_pieces (portNames p) xs (fun _ => (1 : Nat))

def selectedRecords (cap clauses : Nat) (p : Names) (xs : List Coupling) : List Record :=
  choose cap xs.length (records clauses p xs)

def selectedRaw (cap clauses : Nat) (e : Energy) (p : Names) : Energy :=
  let rs := records clauses p e.2
  assemble p e.1 (restrict (selectedRecords cap clauses p e.2) rs)

theorem selected_layout (cap clauses : Nat) (p : Names) (xs : List Coupling) :
    let rs := restrict (selectedRecords cap clauses p xs) (records clauses p xs)
    ∃ offer : List Coupling → Option Profile, recordsWith p xs offer = rs ∧
      (∀ ys m, offer ys = some m → profile clauses p ys = some m) ∧ vanishes (pooled rs) = true := by
  let chosen := selectedRecords cap clauses p xs
  let offer (ys : List Coupling) :=
    let m := profile clauses p ys
    if chosen.contains (m,ys) then m else none
  have valid (ys : List Coupling) (m : Profile) (h : offer ys = some m) :
      profile clauses p ys = some m := by
    change (if chosen.contains (profile clauses p ys,ys) then profile clauses p ys else none) = some m at h
    split at h
    · exact h
    · contradiction
  have ⟨sub,zero⟩ : chosen.Sublist (records clauses p xs) ∧ vanishes (pooled chosen) = true :=
    choose_sound cap xs.length (records clauses p xs)
  have aligned : recordsWith p xs offer = restrict chosen (records clauses p xs) := by
    simp only [recordsWith,records,restrict,List.map_map,Function.comp_def,offer]
  refine ⟨offer,aligned,valid,?_⟩
  change vanishes (pooled (restrict chosen (records clauses p xs))) = true
  unfold pooled
  rw [restrict_profiles,FourBoundary.Select.filter_sublist_exact (ys := chosen) (records_nodup clauses p xs) sub]
  exact zero

theorem selected_raw_exact (cap clauses : Nat) (e : Energy) {p : Names} (ordered : Ordered p) :
    Feasible (selectedRaw cap clauses e p) ↔ Feasible e := by
  obtain ⟨offer,align,valid,zero⟩ := selected_layout cap clauses p e.2
  rw [← align] at zero
  have exactness := offered_assembly_exact ordered e valid zero
  rw [align] at exactness
  exact exactness

theorem selected_raw_mass (cap clauses : Nat) (e : Energy) {p : Names} (ordered : Ordered p) :
    let m := pooled (restrict (selectedRecords cap clauses p e.2) (records clauses p e.2))
    Budget.mass (selectedRaw cap clauses e p) ≤ (scale m).natAbs*Budget.mass e := by
  obtain ⟨offer,align,valid,zero⟩ := selected_layout cap clauses p e.2
  rw [← align] at zero
  have bound := offered_assembly_mass ordered e valid zero
  dsimp only at bound
  rw [align] at bound
  exact bound

theorem selected_raw_rows (cap clauses : Nat) (e : Energy) (p : Names) :
    (selectedRaw cap clauses e p).2.length + ((selectedRecords cap clauses p e.2).map covered).sum =
      10 + e.2.length := by
  let rs := records clauses p e.2
  let chosen := selectedRecords cap clauses p e.2
  have sub : chosen.Sublist rs := (choose_sound cap e.2.length rs).1
  have counts := restrict_rows chosen rs
  rw [FourBoundary.Select.filter_sublist_exact (records_nodup clauses p e.2) sub,
    records_lengths clauses p e.2] at counts
  change (assemble p e.1 (restrict chosen rs)).2.length + _ = _
  simp only [assemble,emit,List.length_append,List.length_map,TripleBoundary.scaleRows]
  change 10 + (retained (restrict chosen rs)).length + (chosen.map covered).sum = _
  omega

def rewriteAt (clauses : Nat) (e : Energy) (p : Names) : Option Energy :=
  let out := Budget.normalize (selectedRaw (128*clauses) clauses e p)
  if out.2.length < e.2.length then some out else none

theorem rewrite_read {clauses : Nat} {e r : Energy} {p : Names} (hit : rewriteAt clauses e p = some r) :
    r = Budget.normalize (selectedRaw (128*clauses) clauses e p) ∧ r.2.length < e.2.length := by
  let out := Budget.normalize (selectedRaw (128*clauses) clauses e p)
  change (if out.2.length < e.2.length then some out else none) = some r at hit
  split at hit
  · have eq : r = out := (Option.some.inj hit).symm
    exact ⟨eq,by rwa [eq]⟩
  · contradiction

theorem rewrite_exact {clauses : Nat} {e r : Energy} {p : Names} (ordered : Ordered p)
    (hit : rewriteAt clauses e p = some r) : Feasible r ↔ Feasible e := by
  rw [(rewrite_read hit).1]
  exact (Budget.normalize_feasible _).trans (selected_raw_exact _ _ _ ordered)

theorem rewrite_of_reward {clauses : Nat} {e : Energy} {p : Names}
    (more : 10 < ((selectedRecords (128*clauses) clauses p e.2).map covered).sum) :
    ∃ out, rewriteAt clauses e p = some out := by
  let raw := selectedRaw (128*clauses) clauses e p
  let out := Budget.normalize raw
  have rows := selected_raw_rows (128*clauses) clauses e p
  have norm : out.2.length ≤ raw.2.length := Budget.transport_count [] raw
  have short : out.2.length < e.2.length := by
    change raw.2.length + _ = _ at rows
    omega
  exact ⟨out,by simpa [rewriteAt,out,raw] using short⟩

theorem rewrite_of_cancellation {clauses : Nat} {e : Energy} {p : Names} {ws : List Record}
    (cap : 16*Budget.edgeMass e.2 ≤ 128*clauses) (ordered : Ordered p)
    (sub : ws.Sublist (records clauses p e.2)) (zero : vanishes (pooled ws) = true)
    (more : 10 < (ws.map covered).sum) : ∃ out, rewriteAt clauses e p = some out := by
  have optimal := choose_optimal (fun k _ => (records_axis_bound ordered e.2 k).trans cap)
    (records_reward clauses p e.2) sub zero
  exact rewrite_of_reward (more.trans_le optimal)

theorem compiled_rewrite_of_reward {f : CNF Nat} {e : Energy} {p : Names} {ws : List Record}
    (compiled : compile f = some e) (ordered : Ordered p)
    (sub : ws.Sublist (records f.length p (FourBoundary.Closure.close f.length e).2))
    (zero : vanishes (pooled ws) = true) (more : 10 < (ws.map covered).sum) :
    ∃ out, rewriteAt f.length (FourBoundary.Closure.close f.length e) p = some out := by
  have bound := FourBoundary.Closure.compiled_charge_cap compiled e.2.length
  change 8*Budget.edgeMass (FourBoundary.Closure.close f.length e).2 ≤ 64*f.length at bound
  exact rewrite_of_cancellation (by omega) ordered sub zero more

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (candidates e.2).findSome? (rewriteAt clauses e)

theorem next_exact {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) : Feasible r ↔ Feasible e := by
  obtain ⟨_,p,_,layout,result,_⟩ := List.findSome?_eq_some_iff.mp hit
  have seen : p ∈ candidates e.2 := by rw [layout]; exact List.mem_append_right _ List.mem_cons_self
  exact rewrite_exact (candidate_ordered seen) result

def follow (clauses : Nat) (e : Energy) : Option Bool := (next clauses e).bind (FourBoundary.Closure.run clauses)

def afterClosed (clauses : Nat) (e : Energy) : Option Bool :=
  (PairBoundary.run clauses e).orElse (fun _ => follow clauses e)

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (TripleBoundary.run clauses e).orElse (fun _ => afterClosed clauses (FourBoundary.Closure.close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

private theorem follow_exact {clauses : Nat} {e : Energy} {ans : Bool} (hit : follow clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases h : next clauses e with
  | none => simp [follow,h] at hit
  | some r =>
    have reply : FourBoundary.Closure.run clauses r = some ans := by simpa [follow,h] using hit
    exact (FourBoundary.Closure.run_exact reply).trans (next_exact h)

theorem solve_exact {f : CNF Nat} {ans : Bool} (hit : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases h : compile f with
  | none => simp [solve,h] at hit
  | some e =>
    have accepted : run f.length e = some ans := by simpa [solve,h] using hit
    have correct : ans = true ↔ Feasible e := by
      cases base : TripleBoundary.run f.length e with
      | some a =>
        have known : TripleBoundary.run f.length e = some ans := by simpa [run,base] using accepted
        exact TripleBoundary.run_exact known
      | none =>
        let closed := FourBoundary.Closure.close f.length e
        have reply : afterClosed f.length closed = some ans := by simpa [run,base,closed] using accepted
        have back := (FourBoundary.Closure.close_properties f.length e).feasible
        cases first : PairBoundary.run f.length closed with
        | some a =>
          have known : PairBoundary.run f.length closed = some ans := by simpa [afterClosed,first] using reply
          have summarized : PairBoundary.Summary.run f.length closed = some ans := by
            simp [PairBoundary.Summary.run,known]
          exact (PairBoundary.Summary.run_exact summarized).trans back
        | none => exact (follow_exact (by simpa [afterClosed,first] using reply)).trans back
    exact correct.trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a h).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a h).2.mpr ha⟩⟩

#print axioms selected_layout
#print axioms selected_raw_exact
#print axioms selected_raw_mass
#print axioms selected_raw_rows
#print axioms rewrite_read
#print axioms rewrite_exact
#print axioms rewrite_of_reward
#print axioms rewrite_of_cancellation
#print axioms compiled_rewrite_of_reward
#print axioms next_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary.Select
