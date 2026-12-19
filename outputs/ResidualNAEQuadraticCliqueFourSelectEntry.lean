import ResidualNAEQuadraticCliqueFourSelectMass
import ResidualNAEQuadraticCliqueFourRewriteEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select

open Cslib.Logic.PL
open Iteration (Feasible)

set_option maxHeartbeats 4200000

def restrict (chosen rs : List Record) : List Record :=
  rs.map fun r => (if chosen.contains r then r.1 else none,r.2)

private theorem restrict_cons (chosen rs : List Record) (m : Option Profile) (ys : List Coupling) :
    restrict chosen ((m,ys)::rs) = (if chosen.contains (m,ys) then m else none,ys)::restrict chosen rs := rfl

theorem filter_sublist_exact {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (unique : xs.Nodup) (sub : ys.Sublist xs) : xs.filter ys.contains = ys := by
  induction sub with
  | slnil => rfl
  | @cons ys xs x h ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp unique
    have none : ys.contains x = false := by simpa using (fun mem => off (h.subset mem) : x ∉ ys)
    simpa only [List.filter_cons,none,Bool.false_eq_true,ite_false] using ih nd
  | @cons_cons ys xs x h ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp unique
    have eq : xs.filter (x::ys).contains = xs.filter ys.contains := by
      apply List.filter_congr
      intro v seen
      have diff : v ≠ x := fun hv => off (hv ▸ seen)
      exact Bool.eq_iff_iff.mpr (by simp [diff])
    simp only [List.filter_cons,List.contains_cons,beq_self_eq_true,Bool.true_or,ite_true,eq,ih nd]

private theorem records_nodup (clauses : Nat) (p : Ports) (xs : List Coupling) :
    (records clauses p xs).Nodup :=
  (PortPartition.pieces_nodup (portNames p) xs).map_on fun _ _ _ _ eq => congrArg Prod.snd eq

private theorem zero_profile : quartic ((0,0,0,0),(0,0,0,0)) = 0 := by decide

private theorem restrict_quartic (chosen rs : List Record) :
    quartic (sumProfiles (menus (restrict chosen rs))) = (total price (rs.filter chosen.contains)).1 := by
  rw [quartic_sum]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨m,ys⟩
    rw [restrict_cons,List.filter_cons]
    by_cases use : chosen.contains (m,ys) = true
    · simp only [use,ite_true]
      cases m <;> simp [menus,total,price,zero_profile] at ih ⊢ <;> omega
    · simp only [use]
      simpa [menus,total,price,zero_profile] using ih

private theorem restrict_rows (chosen rs : List Record) :
    (retained (restrict chosen rs)).length + (total price (rs.filter chosen.contains)).2 =
      (rs.map fun r => r.2.length).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨m,ys⟩
    rw [restrict_cons,List.filter_cons]
    by_cases use : chosen.contains (m,ys) = true
    · simp only [use,ite_true]
      cases m <;> simp [retained,total,price] at ih ⊢ <;> omega
    · simp only [use]
      simp [retained,total,price] at ih ⊢
      omega

def selectedRaw (bound clauses : Nat) (e : Energy) (p : Ports) : Energy :=
  let rs := records clauses p e.2
  assemble p e.1 (restrict (choose bound e.2.length rs) rs)

theorem selected_layout (bound clauses : Nat) (p : Ports) (xs : List Coupling) :
    let rs := restrict (selectedRecords bound clauses p xs) (records clauses p xs)
    ∃ offer : List Coupling → Option Profile, recordsWith p xs offer = rs ∧
      (∀ ys m, offer ys = some m → profile clauses p ys = some m) ∧ quartic (sumProfiles (menus rs)) = 0 := by
  let chosen := selectedRecords bound clauses p xs
  let offer (ys : List Coupling) : Option Profile :=
    let m := profile clauses p ys
    if chosen.contains (m,ys) then m else none
  have valid (ys : List Coupling) (m : Profile) (h : offer ys = some m) :
      profile clauses p ys = some m := by
    change (if chosen.contains (profile clauses p ys,ys) then profile clauses p ys else none) = some m at h
    split at h
    · exact h
    · contradiction
  have align : recordsWith p xs offer = restrict chosen (records clauses p xs) := by
    simp only [records,recordsWith,restrict,List.map_map,Function.comp_def,offer]
  have exactChosen := selected_exact bound clauses p xs
  refine ⟨offer,align,valid,?_⟩
  rw [restrict_quartic,filter_sublist_exact (records_nodup clauses p xs) exactChosen.1]
  exact exactChosen.2

theorem selected_raw_exact (bound clauses : Nat) (e : Energy) {p : Ports} (order : Ordered p) :
    Feasible (selectedRaw bound clauses e p) ↔ Feasible e := by
  obtain ⟨offer,align,valid,zero⟩ := selected_layout bound clauses p e.2
  rw [← align] at zero
  have exactness := offered_rewrite_exact order e valid zero
  rw [align] at exactness
  exact exactness

theorem selected_raw_rows (bound clauses : Nat) (e : Energy) (p : Ports) :
    (selectedRaw bound clauses e p).2.length +
      (total price (selectedRecords bound clauses p e.2)).2 = 6 + e.2.length := by
  let rs := records clauses p e.2
  let picked := selectedRecords bound clauses p e.2
  let kept := restrict picked rs
  have picked_sub : picked.Sublist rs := (selected_exact bound clauses p e.2).1
  have size := restrict_rows picked rs
  rw [filter_sublist_exact (records_nodup clauses p e.2) picked_sub] at size
  have rows : (rs.map fun r => r.2.length).sum = e.2.length := by
    simpa only [rs,records,recordsWith,List.map_map,Function.comp_def] using pieces_rows p e.2
  rw [rows] at size
  change (retained kept).length + (total price picked).2 = e.2.length at size
  change (assemble p e.1 kept).2.length + _ = _
  simp only [assemble,emit,List.length_append,List.length_cons,List.length_nil,TripleBoundary.scaleRows,List.length_map]
  change 6 + (retained kept).length + (total price picked).2 = 6 + e.2.length
  omega

def rewriteAt (clauses : Nat) (e : Energy) (p : Ports) : Option Energy :=
  let r := Budget.normalize (selectedRaw (64*clauses) clauses e p)
  if r.2.length < e.2.length then some r else none

theorem rewrite_exact {clauses : Nat} {e r : Energy} {p : Ports} (order : Ordered p)
    (hit : rewriteAt clauses e p = some r) : Feasible r ↔ Feasible e := by
  let out := Budget.normalize (selectedRaw (64*clauses) clauses e p)
  change (if out.2.length < e.2.length then some out else none) = some r at hit
  split at hit
  · rw [← Option.some.inj hit]
    exact (Budget.normalize_feasible _).trans (selected_raw_exact _ _ _ order)
  · contradiction

theorem rewrite_at_total_of_reward {clauses : Nat} {e : Energy} {p : Ports}
    (more : 6 < (total price (selectedRecords (64*clauses) clauses p e.2)).2) :
    ∃ r, rewriteAt clauses e p = some r := by
  let raw := selectedRaw (64*clauses) clauses e p
  let out := Budget.normalize raw
  have old := selected_raw_rows (64*clauses) clauses e p
  have normalized : out.2.length ≤ raw.2.length := Budget.transport_count [] raw
  have short : out.2.length < e.2.length := by
    change raw.2.length + _ = _ at old
    omega
  exact ⟨out,by simpa [rewriteAt,out,raw] using short⟩

theorem compiled_rewrite_at_total {f : CNF Nat} {e : Energy} {p : Ports} {rs : List Record}
    (compiled : compile f = some e) (order : Ordered p)
    (sub : rs.Sublist (records f.length p (BoundaryClosure.close f.length e).2))
    (zero : (total price rs).1 = 0) (more : 6 < (total price rs).2) :
    ∃ out, rewriteAt f.length (BoundaryClosure.close f.length e) p = some out :=
  rewrite_at_total_of_reward (more.trans_le (selected_maximal order (compiled_box compiled) sub zero))

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (candidates e.2).findSome? (rewriteAt clauses e)

theorem next_exact {clauses : Nat} {e r : Energy} (h : next clauses e = some r) : Feasible r ↔ Feasible e := by
  obtain ⟨_,p,_,partition,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  have seen : p ∈ candidates e.2 := by rw [partition]; exact List.mem_append_right _ List.mem_cons_self
  exact rewrite_exact (candidate_ordered seen) hit

def follow (clauses : Nat) (e : Energy) : Option Bool := (next clauses e).bind (BoundaryClosure.run clauses)

def afterSmaller (clauses : Nat) (e : Energy) : Option Bool :=
  (PairBoundary.run clauses e).orElse (fun _ => follow clauses e)

def run (clauses : Nat) (e : Energy) : Option Bool :=
  (TripleBoundary.run clauses e).orElse (fun _ => afterSmaller clauses (BoundaryClosure.close clauses e))

def solve (f : CNF Nat) : Option Bool := (compile f).bind (run f.length)

theorem follow_exact {clauses : Nat} {e : Energy} {ans : Bool} (h : follow clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases choice : next clauses e with
  | none => simp [follow,choice] at h
  | some r =>
    have reply : BoundaryClosure.run clauses r = some ans := by simpa [follow,choice] using h
    exact (BoundaryClosure.run_exact reply).trans (next_exact choice)

theorem run_exact {clauses : Nat} {e : Energy} {ans : Bool} (h : run clauses e = some ans) :
    ans = true ↔ Feasible e := by
  cases base : TripleBoundary.run clauses e with
  | some b => exact TripleBoundary.run_exact (show TripleBoundary.run clauses e = some ans by simpa [run,base] using h)
  | none =>
    let closed := BoundaryClosure.close clauses e
    have reply : afterSmaller clauses closed = some ans := by simpa [run,base] using h
    have exactReply : ans = true ↔ Feasible closed := by
      cases earlier : PairBoundary.run clauses closed with
      | none => exact follow_exact (by simpa [afterSmaller,earlier] using reply)
      | some b =>
        have hit : PairBoundary.Summary.run clauses closed = some ans := by
          simpa [afterSmaller,earlier,PairBoundary.Summary.run] using reply
        exact PairBoundary.Summary.run_exact hit
    exact exactReply.trans (BoundaryClosure.close_exact clauses e)

theorem solve_exact {f : CNF Nat} {ans : Bool} (h : solve f = some ans) : ans = true ↔ f.Satisfiable := by
  cases source : compile f with
  | none => simp [solve,source] at h
  | some e =>
    have result : run f.length e = some ans := by simpa [solve,source] using h
    exact (run_exact result).trans ⟨fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mp ha⟩,
      fun ⟨a,ha⟩ => ⟨a,(compile_exact a source).2.mpr ha⟩⟩

#print axioms selected_raw_exact
#print axioms selected_raw_rows
#print axioms rewrite_at_total_of_reward
#print axioms compiled_rewrite_at_total
#print axioms next_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Select
