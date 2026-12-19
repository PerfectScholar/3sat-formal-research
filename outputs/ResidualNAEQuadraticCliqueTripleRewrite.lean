import ResidualNAEQuadraticCliqueTripleProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Iteration (Feasible evalInteger evalInteger_exact live_hit)

set_option maxHeartbeats 3100000

abbrev Record := Option Profile × List Coupling

def records (clauses : Nat) (p : Ports) (xs : List Coupling) : List Record :=
  (pieces p xs).map (fun ys => (profile clauses p ys,ys))

def menus (rs : List Record) : List Profile := rs.map (fun r => r.1.getD (0,0,0,0))

def retained (rs : List Record) : List Coupling := rs.flatMap (fun r => if r.1.isSome then [] else r.2)

def scaleRows (d : Int) (xs : List Coupling) : List Coupling := xs.map (fun r => (r.1,d*r.2))

def assemble (p : Ports) (target : Int) (rs : List Record) : Energy :=
  let t := sumProfiles (menus rs)
  let q := emit p t
  (scale t * target - q.1,q.2 ++ scaleRows (scale t) (retained rs))

def rawRewrite (clauses : Nat) (p : Ports) (e : Energy) : Energy := assemble p e.1 (records clauses p e.2)

def pooledProfile (clauses : Nat) (p : Ports) (xs : List Coupling) : Profile := sumProfiles (menus (records clauses p xs))

theorem eval_append (a : Nat → Bool) (xs ys : List Coupling) :
    evalInteger (xs ++ ys) a = evalInteger xs a + evalInteger ys a := by
  simp only [evalInteger,List.map_append,List.sum_append]

theorem eval_scale (d : Int) (xs : List Coupling) (a : Nat → Bool) :
    evalInteger (scaleRows d xs) a = d * evalInteger xs a := by
  induction xs with
  | nil => simp [scaleRows,evalInteger]
  | cons r rs ih =>
    have spin (b : Bool) (w : Int) : intSpin b (d*w) = d*intSpin b w := by cases b <;> simp [intSpin]
    change intSpin (a r.1.1 == a r.1.2) (d*r.2) + evalInteger (scaleRows d rs) a =
      d * (intSpin (a r.1.1 == a r.1.2) r.2 + evalInteger rs a)
    rw [ih,spin,mul_add]

private def selected (p : Ports) (a : Nat → Bool) (r : Record) : Int :=
  (r.1.map (fun m => read m (relative p a))).getD (evalInteger r.2 a)

private theorem selected_sum (p : Ports) (a : Nat → Bool) (rs : List Record) :
    (rs.map (selected p a)).sum = read (sumProfiles (menus rs)) (relative p a) + evalInteger (retained rs) a := by
  rw [sum_read]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨m,ys⟩ := r
    cases m with
    | none =>
      have zero : read (0,0,0,0) (relative p a) = 0 := by rcases relative p a with ⟨_ | _,_ | _⟩ <;> rfl
      simp only [selected,Option.map_none,Option.getD_none,menus,List.map_cons,List.sum_cons,retained,
        List.flatMap_cons,Option.isSome_none,Bool.false_eq_true,ite_false,zero,zero_add,eval_append] at ih ⊢
      omega
    | some m =>
      simp only [selected,Option.map_some,Option.getD_some,menus,List.map_cons,List.sum_cons,retained,
        List.flatMap_cons,Option.isSome_some,ite_true,List.nil_append] at ih ⊢
      omega

theorem combined_parity {clauses : Nat} {p : Ports} (ordered : Ordered p) (xs : List Coupling) :
    UniformParity (sumProfiles (menus (records clauses p xs))) := by
  apply sum_parity
  intro m used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨ys,_,rfl⟩ := List.mem_map.mp hr
  cases h : profile clauses p ys with
  | none => simpa only [h,Option.getD_none] using (show UniformParity (0,0,0,0) by simp [UniformParity])
  | some t => simpa only [h,Option.getD_some] using profile_parity ordered h

private theorem selected_local {p : Ports} (ordered : Ordered p) (clauses : Nat) (a : Nat → Bool) (ys : List Coupling) :
    let cost := selected p a (profile clauses p ys,ys)
    cost ≤ evalInteger ys a ∧ ∃ b, relative p b = relative p a ∧ evalInteger ys b = cost := by
  cases hit : profile clauses p ys with
  | none => exact ⟨by simp [selected],⟨a,rfl,by simp [selected]⟩⟩
  | some m =>
    have result := profile_exact ordered hit (relative p a)
    exact ⟨by simpa [selected,hit] using result.2 a rfl,
      by simpa [selected,hit] using result.1⟩

theorem pooled_score_lift {p : Ports} (ordered : Ordered p) (clauses : Nat) (xs : List Coupling) (a : Nat → Bool) :
    ∃ b, evalInteger xs b = read (pooledProfile clauses p xs) (relative p a) + evalInteger (retained (records clauses p xs)) a := by
  obtain ⟨b,_,got⟩ := realize_piece_values ordered (xs := xs) (s := relative p a)
    (cost := fun ys => selected p a (profile clauses p ys,ys)) (fun ys _ => (selected_local ordered clauses a ys).2)
  refine ⟨b,?_⟩
  rw [got,pooledProfile,← selected_sum]
  simp only [records,List.map_map,Function.comp_def]

theorem assembled_score (p : Ports) (target : Int) (rs : List Record) (parity : UniformParity (sumProfiles (menus rs)))
    (a : Nat → Bool) :
    (emit p (sumProfiles (menus rs))).1 + evalInteger (assemble p target rs).2 a =
      scale (sumProfiles (menus rs)) * (read (sumProfiles (menus rs)) (relative p a) + evalInteger (retained rs) a) := by
  let m := sumProfiles (menus rs)
  change (emit p m).1 + evalInteger ((emit p m).2 ++ scaleRows (scale m) (retained rs)) a = _
  rw [eval_append,eval_scale,← add_assoc]
  change PairBoundary.Summary.score (emit p m) a + scale m * evalInteger (retained rs) a = _
  rw [emit_score p m parity,← mul_add]

theorem raw_rewrite_exact {p : Ports} (ordered : Ordered p) (clauses : Nat) (e : Energy) :
    Feasible (rawRewrite clauses p e) ↔ Feasible e := by
  let rs := records clauses p e.2
  let m := sumProfiles (menus rs)
  let d := scale m
  let q := emit p m
  let out := rawRewrite clauses p e
  have threshold : out.1 = d*e.1-q.1 := rfl
  let cost (a : Nat → Bool) (ys : List Coupling) := selected p a (profile clauses p ys,ys)
  have scores (a : Nat → Bool) : q.1 + evalInteger out.2 a = d * ((pieces p e.2).map (cost a)).sum := by
    have exactScore := assembled_score p e.1 rs (combined_parity ordered e.2) a
    rw [← selected_sum] at exactScore
    change (emit p (sumProfiles (menus rs))).1 + evalInteger (assemble p e.1 rs).2 a =
      scale (sumProfiles (menus rs)) * ((pieces p e.2).map (cost a)).sum
    simpa only [rs,records,cost,List.map_map,Function.comp_def] using exactScore
  change (∃ a, energyCost a out.2 ≤ (out.1 : ℚ)) ↔ ∃ a, energyCost a e.2 ≤ (e.1 : ℚ)
  simp only [← evalInteger_exact,Int.cast_le]
  have dcases : d = 1 ∨ d = 2 := by by_cases h : integral m = true <;> simp [d,scale,h]
  constructor
  · rintro ⟨a,le⟩
    obtain ⟨b,exactValue⟩ := pooled_score_lift ordered clauses e.2 a
    have eq : q.1 + evalInteger out.2 a = d *
        (read (pooledProfile clauses p e.2) (relative p a) + evalInteger (retained rs) a) :=
      assembled_score p e.1 rs (combined_parity ordered e.2) a
    rw [← exactValue] at eq
    exact ⟨b,by rcases dcases with eqd | eqd <;> rw [eqd] at eq threshold <;> omega⟩
  · rintro ⟨a,le⟩
    have lower := List.sum_le_sum (l := pieces p e.2) (f := cost a) (g := fun ys => evalInteger ys a)
      (fun ys _ => (selected_local ordered clauses a ys).1)
    rw [eval_pieces] at lower
    have eq := scores a
    exact ⟨a,by rcases dcases with eqd | eqd <;> rw [eqd] at eq threshold <;> omega⟩

def candidates (xs : List Coupling) : List Ports :=
  let ns := liveNames xs
  (PairBoundary.candidates xs).flatMap (fun xy => (ns.filter (fun z => decide (xy.2 < z))).map (fun z => (xy.1,xy.2,z)))

theorem candidate_spec {xs : List Coupling} {p : Ports} (h : p ∈ candidates xs) :
    Ordered p ∧ p.1 ∈ liveNames xs ∧ p.2.1 ∈ liveNames xs ∧ p.2.2 ∈ liveNames xs := by
  obtain ⟨xy,hxy,seen⟩ := List.mem_flatMap.mp h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp seen
  obtain ⟨first,second,xy⟩ := PairBoundary.candidate_spec.mp hxy
  obtain ⟨last,before⟩ := List.mem_filter.mp hz
  exact ⟨⟨xy,of_decide_eq_true before⟩,first,second,last⟩

def rewriteAt (clauses : Nat) (e : Energy) (p : Ports) : Option Energy :=
  let q := Budget.normalize (rawRewrite clauses p e)
  if q.2.length < e.2.length then some q else none

def next (clauses : Nat) (e : Energy) : Option Energy :=
  (candidates e.2).findSome? (rewriteAt clauses e)

theorem rewrite_read {clauses : Nat} {e r : Energy} {p : Ports} (h : rewriteAt clauses e p = some r) :
    r = Budget.normalize (rawRewrite clauses p e) ∧ r.2.length < e.2.length := by
  let q := Budget.normalize (rawRewrite clauses p e)
  change (if q.2.length < e.2.length then some q else none) = some r at h
  split at h
  · rename_i short
    have eq := (Option.some.inj h).symm
    exact ⟨eq,by rw [eq]; exact short⟩
  · contradiction

theorem next_witness {clauses : Nat} {e r : Energy} (h : next clauses e = some r) :
    ∃ p ∈ candidates e.2, rewriteAt clauses e p = some r := by
  obtain ⟨_,p,_,partition,choice,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨p,by rw [partition]; exact List.mem_append_right _ List.mem_cons_self,choice⟩

theorem next_exact {clauses : Nat} {e r : Energy} (h : next clauses e = some r) : Feasible r ↔ Feasible e := by
  obtain ⟨p,seen,hit⟩ := next_witness h
  rw [(rewrite_read hit).1]
  exact (Budget.normalize_feasible _).trans (raw_rewrite_exact (candidate_spec seen).1 clauses e)

#print axioms raw_rewrite_exact
#print axioms pooled_score_lift
#print axioms assembled_score
#print axioms next_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
