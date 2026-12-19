
import ResidualTransversalOrientation
import ResidualChainPrivateOccurrenceBoundary

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation

open Cslib.Logic.PL
open ConflictTransversal (Instance Adjacent HasTransversal Meets Independent)
open ConflictTransversal.Orientation (adjacent adjacent_exact label)

set_option maxHeartbeats 1450000

abbrev Tag := Nat × Literal Nat
abbrev Plan := List Tag × List Nat

def vertices (g : Instance Nat) : List Nat :=
  (g.1.flatten ++ ConflictTransversal.ComponentHall.incident g.2).dedup

theorem vertex_of_demand {g : Instance Nat} {r : List Nat} {v : Nat} (used : r ∈ g.1) (hv : v ∈ r) :
    v ∈ vertices g :=
  List.mem_dedup.mpr (List.mem_append_left _ (List.mem_flatten.mpr ⟨r,used,hv⟩))

theorem vertices_of_edge {g : Instance Nat} {e : Nat × Nat} (h : e ∈ g.2) :
    e.1 ∈ vertices g ∧ e.2 ∈ vertices g := by
  have listed (v) (hv : v ∈ [e.1,e.2]) : v ∈ vertices g :=
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,h,hv⟩))
  exact ⟨listed _ (by simp),listed _ (by simp)⟩

def tags (g : Instance Nat) : List Tag := (vertices g).map fun v => (v,label g v)

def conflict (g : Instance Nat) (u v : Tag) : Bool :=
  adjacent g.2 u.1 v.1 != ((u.2.1 == v.2.1) && (u.2.2 != v.2.2))

def blocked (g : Instance Nat) (ts : List Tag) : List Nat :=
  ((ts.filter (fun u => ts.any (conflict g u))).map (fun u => u.2.1)).dedup

def prepare (g : Instance Nat) : Plan := let ts := tags g; (ts,blocked g ts)

def read (ts : List Tag) (v : Nat) : Literal Nat :=
  ((ts.find? (fun t => t.1 == v)).map Prod.snd).getD (v,true)

theorem read_exact {g : Instance Nat} {v : Nat} (live : v ∈ vertices g) :
    read (tags g) v = label g v := by
  unfold read
  cases ans : (tags g).find? (fun t => t.1 == v) with
  | none =>
    exact ((List.find?_eq_none.mp ans) (v,label g v) (List.mem_map_of_mem live) (beq_self_eq_true _)).elim
  | some t =>
    have atX : (t.1 == v) = true := List.find?_some (p := fun t : Tag => t.1 == v) ans
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some ans)
    obtain rfl := beq_iff_eq.mp atX
    rfl

def rootOf (g : Instance Nat) (v : Nat) : Nat := (label g v).1

def sideOf (g : Instance Nat) (v : Nat) : Bool := (label g v).2

def rewriteLit (p : Plan) (v : Nat) : Literal Nat :=
  let a := read p.1 v
  if p.2.contains a.1 then (2*v+1,true) else (2*a.1,a.2)

def quotient (g : Instance Nat) (p : Plan) : CNF Nat :=
  ((g.1.map fun B => (B.map (rewriteLit p)).dedup) ++
    (g.2.map fun e => [(rewriteLit p e.1).negate,(rewriteLit p e.2).negate])).filter
      (fun r => !SignedPropagationSubstitution.tautology r)

theorem equation {g : Instance Nat} {x y : Nat}
    (hx : x ∈ vertices g) (hy : y ∈ vertices g)
    (good : rootOf g x ∉ blocked g (tags g)) :
    Adjacent g.2 x y ↔ rootOf g x = rootOf g y ∧ sideOf g x ≠ sideOf g y := by
  let u := (x,label g x)
  let v := (y,label g y)
  have uAt : u ∈ tags g := List.mem_map_of_mem hx
  have vAt : v ∈ tags g := List.mem_map_of_mem hy
  have ok : conflict g u v = false := Bool.eq_false_iff.mpr (fun bug => good
    (List.mem_dedup.mpr (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨uAt,
      List.any_eq_true.mpr ⟨v,vAt,bug⟩⟩,rfl⟩)))
  have bits : adjacent g.2 x y = ((rootOf g x == rootOf g y) && (sideOf g x != sideOf g y)) := by
    simpa [conflict,u,v,rootOf,sideOf] using ok
  rw [← adjacent_exact,bits]
  simp

theorem rewritten {g : Instance Nat} {v : Nat} (live : v ∈ vertices g) :
    rewriteLit (prepare g) v =
      if rootOf g v ∈ blocked g (tags g) then (2*v+1,true) else (2*rootOf g v,sideOf g v) := by
  simp only [rewriteLit,prepare,read_exact live,rootOf,sideOf,List.contains_iff_mem]
  split <;> simp_all

private theorem eval_compiled (g : Instance Nat) (p : Plan) (a : Nat → Bool) :
    (quotient g p).eval a = true ↔
      Meets (fun v => (rewriteLit p v).eval a) g.1 ∧
        Independent (fun v => (rewriteLit p v).eval a) g.2 := by
  let demandRows : CNF Nat := g.1.map (fun B => (B.map (rewriteLit p)).dedup)
  let denials : CNF Nat := g.2.map (fun e => [(rewriteLit p e.1).negate,(rewriteLit p e.2).negate])
  have exactFilter : (quotient g p).eval a = true ↔ (demandRows ++ denials : CNF Nat).eval a = true := by
    simp only [CNF.eval_eq_true_iff,quotient,List.mem_filter]
    constructor
    · intro h r used
      cases mode : SignedPropagationSubstitution.tautology r
      · exact h r ⟨used,by simp [mode]⟩
      · exact SignedPropagationSubstitution.tautology_true r a mode
    · exact fun h r used => h r used.1
  rw [exactFilter,CNF.eval_append,Bool.and_eq_true]
  apply and_congr
  · constructor
    · intro all B used
      have hit := (CNF.eval_eq_true_iff ..).mp all _ (List.mem_map_of_mem used)
      obtain ⟨l,hl,sat⟩ := (Clause.eval_eq_true_iff ..).mp hit
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
      exact ⟨v,hv,beq_iff_eq.mpr sat⟩
    · intro hits
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨B,hB,rfl⟩ := List.mem_map.mp used
      obtain ⟨v,hv,yes⟩ := hits B hB
      exact (Clause.eval_eq_true_iff ..).mpr ⟨rewriteLit p v,
        List.mem_dedup.mpr (List.mem_map_of_mem hv),beq_iff_eq.mp yes⟩
  · constructor
    · intro all e he first
      have hit := (CNF.eval_eq_true_iff ..).mp all _ (List.mem_map_of_mem he)
      simpa [Clause.eval_cons,Literal.eval_negate,first] using hit
    · intro safe
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
      cases first : (rewriteLit p e.1).eval a
      · simp [Clause.eval_cons,Literal.eval_negate,first]
      · have second := safe e he first
        simp [Clause.eval_cons,Literal.eval_negate,first,second]

def witnesses (g : Instance Nat) (chosen : Nat → Bool) (n : Nat) : Bool :=
  if n % 2 = 0 then (vertices g).any (fun x => (rootOf g x == n / 2) && sideOf g x && chosen x)
  else chosen (n / 2)

private theorem witness_even (g : Instance Nat) (chosen : Nat → Bool) (v : Nat) :
    witnesses g chosen (2*v) = (vertices g).any (fun x => (rootOf g x == v) && sideOf g x && chosen x) := by
  have h : 2*v % 2 = 0 := by omega
  have eq : 2*v / 2 = v := by omega
  simp only [witnesses,ite_eq_left h,eq]

private theorem witness_odd (g : Instance Nat) (chosen : Nat → Bool) (v : Nat) :
    witnesses g chosen (2*v+1) = chosen v := by
  have h : (2*v+1) % 2 ≠ 0 := by omega
  have eq : (2*v+1) / 2 = v := by omega
  simp only [witnesses,ite_eq_right h,eq]

private theorem independent_disallows {g : Instance Nat} {chosen : Nat → Bool} {u v : Nat}
    (safe : Independent chosen g.2) (edge : Adjacent g.2 u v)
    (yes : chosen u = true) (other : chosen v = true) : False := by
  rcases edge with l | r
  · exact Bool.false_ne_true ((safe _ l yes).symm.trans other)
  · exact Bool.false_ne_true ((safe _ r other).symm.trans yes)

private theorem replay_pick {g : Instance Nat} {chosen : Nat → Bool} {x : Nat}
    (safe : Independent chosen g.2) (live : x ∈ vertices g) (on : chosen x = true) :
    (rewriteLit (prepare g) x).eval (witnesses g chosen) = true := by
  rw [rewritten live]
  split
  · simp [Literal.eval,witness_odd,on]
  · rename_i good
    change (witnesses g chosen (2*rootOf g x) == sideOf g x) = true
    rw [witness_even,beq_iff_eq]
    cases bit : sideOf g x with
    | true =>
      exact List.any_eq_true.mpr ⟨x,live,by simp [bit,on]⟩
    | false =>
      apply Bool.eq_false_iff.mpr
      intro plus
      obtain ⟨y,liveY,hy⟩ := List.any_eq_true.mp plus
      simp only [Bool.and_eq_true,beq_iff_eq] at hy
      have adj := (equation live liveY good).mpr ⟨hy.1.1.symm,by simp [bit,hy.1.2]⟩
      exact independent_disallows safe adj on hy.2

private theorem replay_independent {g : Instance Nat} {chosen : Nat → Bool} (safe : Independent chosen g.2) :
    Independent (fun v => (rewriteLit (prepare g) v).eval (witnesses g chosen)) g.2 := by
  rintro ⟨u,v⟩ edge on
  obtain ⟨hu,hv⟩ := vertices_of_edge edge
  change (rewriteLit (prepare g) u).eval (witnesses g chosen) = true at on
  change (rewriteLit (prepare g) v).eval (witnesses g chosen) = false
  rw [rewritten (show u ∈ vertices g from hu)] at on
  rw [rewritten (show v ∈ vertices g from hv)]
  by_cases uBad : rootOf g u ∈ blocked g (tags g)
  · by_cases vBad : rootOf g v ∈ blocked g (tags g)
    · simp only [ite_eq_left uBad,Literal.eval,witness_odd,beq_true] at on
      simpa [vBad,Literal.eval,witness_odd] using safe (u,v) edge on
    · have same := ((equation hv hu vBad).mp (.inr edge)).1
      rw [same] at vBad
      exact (vBad uBad).elim
  · have ⟨same,opposite⟩ := (equation hu hv uBad).mp (.inl edge)
    have vGood : rootOf g v ∉ blocked g (tags g) := fun h => uBad (same.symm ▸ h)
    rw [ite_eq_right uBad] at on
    have mode : witnesses g chosen (2*rootOf g u) = sideOf g u := beq_iff_eq.mp on
    rw [ite_eq_right vGood]
    change (witnesses g chosen (2*rootOf g v) == sideOf g v) = false
    rw [← show rootOf g u = rootOf g v from same,mode]
    exact Bool.eq_false_iff.mpr (fun sameSide => opposite (beq_iff_eq.mp sameSide))

theorem quotient_exact (g : Instance Nat) : (quotient g (prepare g)).Satisfiable ↔ HasTransversal g := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(eval_compiled g _ _).mp model⟩
  · rintro ⟨pick,hits,safe⟩
    refine ⟨witnesses g pick,(eval_compiled g _ _).mpr ⟨?_,replay_independent safe⟩⟩
    intro B used
    obtain ⟨x,hx,on⟩ := hits B used
    exact ⟨x,hx,replay_pick safe (vertex_of_demand used hx) on⟩

#print axioms read_exact
#print axioms equation
#print axioms quotient_exact

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation
