import ResidualNAEQuadraticCliqueFourProfiles
import ResidualNAEQuadraticCliqueTripleRewrite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Iteration (Feasible evalInteger evalInteger_exact)
open TripleBoundary (eval_append eval_scale scaleRows)

set_option maxHeartbeats 3500000

abbrev Record := Option Profile × List Coupling

def recordsWith (p : Ports) (xs : List Coupling) (offer : List Coupling → Option Profile) : List Record :=
  (pieces p xs).map (fun ys => (offer ys,ys))

def records (clauses : Nat) (p : Ports) (xs : List Coupling) : List Record :=
  recordsWith p xs (profile clauses p)

def menus (rs : List Record) : List Profile := rs.map (fun r => r.1.getD ((0,0,0,0),(0,0,0,0)))

def retained (rs : List Record) : List Coupling := rs.flatMap (fun r => if r.1.isSome then [] else r.2)

def assemble (p : Ports) (target : Int) (rs : List Record) : Energy :=
  let t := sumProfiles (menus rs)
  let q := emit p t
  (scale t * target - q.1,q.2 ++ scaleRows (scale t) (retained rs))

def pooledProfile (clauses : Nat) (p : Ports) (xs : List Coupling) : Profile := sumProfiles (menus (records clauses p xs))

def rawRewrite (clauses : Nat) (p : Ports) (e : Energy) : Energy := assemble p e.1 (records clauses p e.2)

private theorem quartic_zero_profile : quartic ((0,0,0,0),(0,0,0,0)) = 0 := by decide

theorem quartic_sum (ms : List Profile) : quartic (sumProfiles ms) = (ms.map quartic).sum := by
  induction ms with
  | nil => exact quartic_zero_profile
  | cons m ms ih =>
    have readHead (s : State) : read (sumProfiles (m::ms)) s = read m s + read (sumProfiles ms) s := by
      simp only [sum_read,List.map_cons,List.sum_cons]
    have spin_add (b : Bool) (u v : Int) : intSpin b (u+v) = intSpin b u + intSpin b v := by
      cases b <;> simp [intSpin,add_comm]
    simp only [quartic,numerator,readHead,spin_add,List.sum_map_add,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

private def selected (p : Ports) (a : Nat → Bool) (r : Record) : Int :=
  (r.1.map (fun m => read m (agreement p a))).getD (evalInteger r.2 a)

private theorem selected_sum (p : Ports) (a : Nat → Bool) (rs : List Record) :
    (rs.map (selected p a)).sum = read (sumProfiles (menus rs)) (agreement p a) + evalInteger (retained rs) a := by
  rw [sum_read]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨m,ys⟩ := r
    cases m with
    | none =>
      have zero : read ((0,0,0,0),(0,0,0,0)) (agreement p a) = 0 := by
        rcases agreement p a with ⟨_ | _,_ | _,_ | _⟩ <;> rfl
      simp only [selected,Option.map_none,Option.getD_none,menus,List.map_cons,List.sum_cons,retained,
        List.flatMap_cons,Option.isSome_none,Bool.false_eq_true,ite_false,zero,zero_add,eval_append] at ih ⊢
      omega
    | some m =>
      simp only [selected,Option.map_some,Option.getD_some,menus,List.map_cons,List.sum_cons,retained,
        List.flatMap_cons,Option.isSome_some,ite_true,List.nil_append] at ih ⊢
      omega

theorem combined_parity {clauses : Nat} {p : Ports} (ordered : Ordered p) (xs : List Coupling)
    {offer : List Coupling → Option Profile}
    (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m) :
    UniformParity (sumProfiles (menus (recordsWith p xs offer))) := by
  apply sum_parity
  intro m used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
  cases h : offer ys with
  | none =>
    have zero : UniformParity ((0,0,0,0),(0,0,0,0)) := by
      rintro ⟨_ | _,_ | _,_ | _⟩ <;> rfl
    simpa only [h,Option.getD_none] using zero
  | some t => simpa only [h,Option.getD_some] using profile_parity ordered (valid ys t h)

private theorem selected_local {p : Ports} {clauses : Nat} (ordered : Ordered p)
    (a : Nat → Bool) (ys : List Coupling) (offer : Option Profile)
    (valid : ∀ m, offer = some m → profile clauses p ys = some m) :
    let cost := selected p a (offer,ys)
    cost ≤ evalInteger ys a ∧ ∃ b, agreement p b = agreement p a ∧ evalInteger ys b = cost := by
  cases hit : offer with
  | none => exact ⟨by simp [selected],⟨a,rfl,by simp [selected]⟩⟩
  | some m =>
    have result := profile_exact ordered (valid m hit) (agreement p a)
    exact ⟨by simpa [selected,hit] using result.2 a rfl,by simpa [selected,hit] using result.1⟩

theorem offered_score_lift {p : Ports} {clauses : Nat} (ordered : Ordered p) (xs : List Coupling)
    {offer : List Coupling → Option Profile}
    (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m) (a : Nat → Bool) :
    let rs := recordsWith p xs offer
    ∃ b, evalInteger xs b = read (sumProfiles (menus rs)) (agreement p a) + evalInteger (retained rs) a := by
  obtain ⟨b,_,got⟩ := realize_piece_values ordered (xs := xs) (s := agreement p a)
    (cost := fun ys => selected p a (offer ys,ys)) (fun ys _ => (selected_local ordered a ys (offer ys) (valid ys)).2)
  refine ⟨b,?_⟩
  rw [got,← selected_sum]
  simp only [recordsWith,List.map_map,Function.comp_def]

theorem pooled_score_lift {p : Ports} (ordered : Ordered p) (clauses : Nat) (xs : List Coupling) (a : Nat → Bool) :
    ∃ b, evalInteger xs b = read (pooledProfile clauses p xs) (agreement p a) + evalInteger (retained (records clauses p xs)) a :=
  offered_score_lift ordered xs (clauses := clauses) (offer := profile clauses p) (fun _ _ h => h) a

theorem assembled_score (p : Ports) (target : Int) (rs : List Record) (parity : UniformParity (sumProfiles (menus rs)))
    (degreeTwo : quartic (sumProfiles (menus rs)) = 0) (a : Nat → Bool) :
    (emit p (sumProfiles (menus rs))).1 + evalInteger (assemble p target rs).2 a =
      scale (sumProfiles (menus rs)) * (read (sumProfiles (menus rs)) (agreement p a) + evalInteger (retained rs) a) := by
  let m := sumProfiles (menus rs)
  change (emit p m).1 + evalInteger ((emit p m).2 ++ scaleRows (scale m) (retained rs)) a = _
  rw [eval_append,eval_scale,← add_assoc,emit_score p a parity degreeTwo,← mul_add]

theorem offered_rewrite_exact {p : Ports} {clauses : Nat} (ordered : Ordered p) (e : Energy)
    {offer : List Coupling → Option Profile}
    (valid : ∀ ys m, offer ys = some m → profile clauses p ys = some m)
    (degreeTwo : quartic (sumProfiles (menus (recordsWith p e.2 offer))) = 0) :
    Feasible (assemble p e.1 (recordsWith p e.2 offer)) ↔ Feasible e := by
  let rs := recordsWith p e.2 offer
  let m := sumProfiles (menus rs)
  let d := scale m
  let q := emit p m
  let out := assemble p e.1 rs
  have threshold : out.1 = d*e.1-q.1 := rfl
  let cost (a : Nat → Bool) (ys : List Coupling) := selected p a (offer ys,ys)
  have scores (a : Nat → Bool) : q.1 + evalInteger out.2 a = d * ((pieces p e.2).map (cost a)).sum := by
    have exactScore := assembled_score p e.1 rs (combined_parity ordered e.2 valid) degreeTwo a
    rw [← selected_sum] at exactScore
    change (emit p (sumProfiles (menus rs))).1 + evalInteger (assemble p e.1 rs).2 a =
      scale (sumProfiles (menus rs)) * ((pieces p e.2).map (cost a)).sum
    simpa only [rs,recordsWith,cost,List.map_map,Function.comp_def] using exactScore
  change (∃ a, energyCost a out.2 ≤ (out.1 : ℚ)) ↔ ∃ a, energyCost a e.2 ≤ (e.1 : ℚ)
  simp only [← evalInteger_exact,Int.cast_le]
  have dcases : d = 1 ∨ d = 2 := by by_cases h : integral m = true <;> simp [d,scale,h]
  constructor
  · rintro ⟨a,le⟩
    obtain ⟨b,exactValue⟩ := offered_score_lift ordered e.2 valid a
    have eq : q.1 + evalInteger out.2 a = d * (read m (agreement p a) + evalInteger (retained rs) a) :=
      assembled_score p e.1 rs (combined_parity ordered e.2 valid) degreeTwo a
    change evalInteger e.2 b = read m (agreement p a) + evalInteger (retained rs) a at exactValue
    rw [← exactValue] at eq
    exact ⟨b,by rcases dcases with eqd | eqd <;> rw [eqd] at eq threshold <;> omega⟩
  · rintro ⟨a,le⟩
    have lower := List.sum_le_sum (l := pieces p e.2) (f := cost a) (g := fun ys => evalInteger ys a)
      (fun ys _ => (selected_local ordered a ys (offer ys) (valid ys)).1)
    change _ ≤ ((PortPartition.pieces (portNames p) e.2).map (fun ys => evalInteger ys a)).sum at lower
    rw [PortPartition.eval_pieces] at lower
    have eq := scores a
    exact ⟨a,by rcases dcases with eqd | eqd <;> rw [eqd] at eq threshold <;> omega⟩

theorem raw_rewrite_exact {p : Ports} (ordered : Ordered p) (clauses : Nat) (e : Energy)
    (degreeTwo : quartic (pooledProfile clauses p e.2) = 0) : Feasible (rawRewrite clauses p e) ↔ Feasible e :=
  offered_rewrite_exact ordered e (clauses := clauses) (offer := profile clauses p) (fun _ _ h => h) degreeTwo

def candidates (xs : List Coupling) : List Ports :=
  let ns := liveNames xs
  (TripleBoundary.candidates xs).flatMap (fun p => (ns.filter (fun w => decide (p.2.2 < w))).map (fun w => (p.1,p.2.1,p.2.2,w)))

theorem candidate_ordered {xs : List Coupling} {p : Ports} (h : p ∈ candidates xs) : Ordered p := by
  obtain ⟨t,ht,remaining⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp remaining
  obtain ⟨ordered,_,_,_⟩ := TripleBoundary.candidate_spec ht
  exact ⟨ordered.1,ordered.2,of_decide_eq_true (List.mem_filter.mp hw).2⟩

def rewriteAt (clauses : Nat) (e : Energy) (p : Ports) : Option Energy :=
  let rs := records clauses p e.2
  if quartic (sumProfiles (menus rs)) == 0 then
    let q := Budget.normalize (assemble p e.1 rs)
    if q.2.length < e.2.length then some q else none
  else none

def next (clauses : Nat) (e : Energy) : Option Energy := (candidates e.2).findSome? (rewriteAt clauses e)

theorem rewrite_read {clauses : Nat} {e r : Energy} {p : Ports} (h : rewriteAt clauses e p = some r) :
    quartic (pooledProfile clauses p e.2) = 0 ∧ r = Budget.normalize (rawRewrite clauses p e) ∧ r.2.length < e.2.length := by
  let q := Budget.normalize (rawRewrite clauses p e)
  change (if quartic (pooledProfile clauses p e.2) == 0 then
    if q.2.length < e.2.length then some q else none else none) = some r at h
  split at h
  · rename_i zero
    split at h
    · rename_i short
      have eq := (Option.some.inj h).symm
      exact ⟨beq_iff_eq.mp zero,eq,by rw [eq]; exact short⟩
    · contradiction
  · contradiction

theorem next_exact {clauses : Nat} {e r : Energy} (h : next clauses e = some r) : Feasible r ↔ Feasible e := by
  obtain ⟨_,p,_,partition,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  have seen : p ∈ candidates e.2 := by rw [partition]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨zero,eq,_⟩ := rewrite_read hit
  rw [eq]
  exact (Budget.normalize_feasible _).trans (raw_rewrite_exact (candidate_ordered seen) clauses e zero)

#print axioms quartic_sum
#print axioms offered_rewrite_exact
#print axioms raw_rewrite_exact
#print axioms next_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
