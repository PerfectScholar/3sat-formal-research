import ResidualNAEQuadraticCliqueTripleMass
import ResidualNAEQuadraticCliqueTripleRewriteResources
import ResidualNAEQuadraticCliquePairSummarySweep

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover

open Iteration (evalInteger)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (expand lookup)

set_option maxHeartbeats 3000000

def UniformModFour (xs : List Coupling) : Prop := ∀ a b, evalInteger xs a % 4 = evalInteger xs b % 4

theorem normalize_uniform_mod_four {e : Energy} (h : UniformModFour e.2) : UniformModFour (Budget.normalize e).2 := by
  have empty (a : Nat → Bool) : expand [] a = a := by funext v; simp [expand,lookup]
  have reading (a : Nat → Bool) : evalInteger e.2 a = evalInteger (Budget.normalize e).2 a -
      (Budget.transport [] (0,e.2)).1 := by
    change evalInteger e.2 a = evalInteger (Budget.transport [] (0,e.2)).2 a - (Budget.transport [] (0,e.2)).1
    simpa only [empty] using PairBoundary.transported_value [] e.2 a
  intro a b
  have x := reading a
  have y := reading b
  have m := h a b
  omega

namespace TripleBoundary

private def boundaryModel (p : Ports) (s : State) (v : Nat) : Bool :=
  if v = p.2.1 then s.1 else if v = p.2.2 then s.2 else false

private theorem boundary_state {p : Ports} (h : Ordered p) (s : State) : relative p (boundaryModel p s) = s := by
  rcases s with ⟨a,b⟩
  simp [boundaryModel,relative,Nat.ne_of_lt h.1,Nat.ne_of_lt (h.1.trans h.2),Nat.ne_of_gt h.2]

theorem integral_of_realizations {p : Ports} (realize : Function.Surjective (relative p))
    {xs tail : List Coupling} {m : Profile}
    (h : UniformModFour xs)
    (lift : ∀ a, ∃ b, evalInteger xs b = read m (relative p a) + evalInteger tail a) : integral m = true := by
  obtain ⟨a,sa⟩ := realize (false,false)
  obtain ⟨b,sb⟩ := realize (false,true)
  obtain ⟨c,sc⟩ := realize (true,false)
  let d := xorModel a b c
  have sd : relative p d = (true,true) := by
    change relative p (xorModel a b c) = _
    rw [relative_xor,sa,sb,sc]
    rfl
  obtain ⟨a',ha⟩ := lift a
  obtain ⟨b',hb⟩ := lift b
  obtain ⟨c',hc⟩ := lift c
  obtain ⟨d',hd⟩ := lift d
  have congr₁ := h a' b'
  have congr₂ := h a' c'
  have congr₃ := h a' d'
  have sum := xor_score_mod_four tail a b c
  change (evalInteger tail a + evalInteger tail b + evalInteger tail c + evalInteger tail d) % 4 = 0 at sum
  simp only [sa,sb,sc,sd,read] at ha hb hc hd
  have liftSum : (evalInteger xs a' + evalInteger xs b' + evalInteger xs c' + evalInteger xs d') % 4 = 0 := by
    omega
  have totals : evalInteger xs a' + evalInteger xs b' + evalInteger xs c' + evalInteger xs d' =
      (m.1 + m.2.1 + m.2.2.1 + m.2.2.2) + (evalInteger tail a + evalInteger tail b + evalInteger tail c + evalInteger tail d) := by
    rw [ha,hb,hc,hd]
    ring
  rw [totals] at liftSum
  simp only [integral,numerators,beq_iff_eq]
  change (m.1 + m.2.1 + m.2.2.1 + m.2.2.2) % 4 = 0
  omega

theorem integral_of_lift {p : Ports} (ordered : Ordered p) {xs tail : List Coupling} {m : Profile}
    (h : UniformModFour xs)
    (lift : ∀ a, ∃ b, evalInteger xs b = read m (relative p a) + evalInteger tail a) : integral m = true :=
  integral_of_realizations (fun s => ⟨boundaryModel p s,boundary_state ordered s⟩) h lift

theorem scale_of_uniform {p : Ports} (ordered : Ordered p) (clauses : Nat) {xs : List Coupling} (h : UniformModFour xs) :
    scale (pooledProfile clauses p xs) = 1 := by
  have legal := integral_of_lift ordered h (pooled_score_lift ordered clauses xs)
  simp [scale,legal]

private theorem read_parity {m : Profile} (h : UniformParity m) (s t : State) : read m s % 2 = read m t % 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rcases s with ⟨_ | _,_ | _⟩ <;> rcases t with ⟨_ | _,_ | _⟩ <;> simp only [read] <;> omega

theorem raw_rewrite_uniform {p : Ports} (ordered : Ordered p) (clauses : Nat) (e : Energy)
    (h : UniformModFour e.2 ∨ scale (pooledProfile clauses p e.2) = 2) :
    UniformModFour (rawRewrite clauses p e).2 := by
  let rs := records clauses p e.2
  let m := pooledProfile clauses p e.2
  let q := emit p m
  let tail := retained rs
  have parity : UniformParity m := combined_parity ordered e.2
  intro a b
  have eqA : q.1 + evalInteger (rawRewrite clauses p e).2 a = scale m * (read m (relative p a) + evalInteger tail a) :=
    assembled_score p e.1 rs parity a
  have eqB : q.1 + evalInteger (rawRewrite clauses p e).2 b = scale m * (read m (relative p b) + evalInteger tail b) :=
    assembled_score p e.1 rs parity b
  rcases h with old | doubled
  · have d : scale m = 1 := scale_of_uniform ordered clauses old
    obtain ⟨a',liftA⟩ := pooled_score_lift ordered clauses e.2 a
    obtain ⟨b',liftB⟩ := pooled_score_lift ordered clauses e.2 b
    have modEq := old a' b'
    change evalInteger e.2 a' = read m (relative p a) + evalInteger tail a at liftA
    change evalInteger e.2 b' = read m (relative p b) + evalInteger tail b at liftB
    rw [d] at eqA eqB
    omega
  · change scale m = 2 at doubled
    rw [doubled] at eqA eqB
    have p₁ := read_parity parity (relative p a) (relative p b)
    have p₂ := PairBoundary.Summary.eval_parity tail a b
    omega

theorem rewrite_uniform {clauses : Nat} {p : Ports} (ordered : Ordered p) {e r : Energy}
    (hit : rewriteAt clauses e p = some r)
    (h : UniformModFour e.2 ∨ scale (pooledProfile clauses p e.2) = 2) : UniformModFour r.2 := by
  rw [(rewrite_read hit).1]
  exact normalize_uniform_mod_four (raw_rewrite_uniform ordered clauses e h)

theorem next_dilation {clauses : Nat} {e r : Energy} (h : next clauses e = some r) :
    ∃ d : Int, (d = 1 ∨ d = 2) ∧
      (UniformModFour e.2 → d = 1 ∧ UniformModFour r.2) ∧
      (d = 2 → UniformModFour r.2) ∧ Budget.mass r ≤ d.natAbs * Budget.mass e := by
  obtain ⟨p,seen,hit⟩ := next_witness h
  let m := pooledProfile clauses p e.2
  have ordered := (candidate_spec seen).1
  refine ⟨scale m,?_,?_,?_,?_⟩
  · by_cases h : integral m = true <;> simp [scale,h]
  · intro old
    exact ⟨scale_of_uniform ordered clauses old,rewrite_uniform ordered hit (Or.inl old)⟩
  · exact fun d => rewrite_uniform ordered hit (Or.inr d)
  · rw [(rewrite_read hit).1]
    exact (Budget.transport_mass [] _).trans (raw_rewrite_mass ordered clauses e)

end TripleBoundary

namespace PairBoundary.Summary

theorem raw_rewrite_uniform {p : Key} (apart : p.1 ≠ p.2) (clauses : Nat) (e : Energy)
    (h : UniformModFour e.2) : UniformModFour (rawRewrite clauses p e).2 := by
  intro a b
  obtain ⟨x,eqA⟩ := raw_rewrite_lift apart clauses e a
  obtain ⟨y,eqB⟩ := raw_rewrite_lift apart clauses e b
  have congr := h x y
  omega

theorem next_uniform {clauses : Nat} {e r : Energy} (hit : next clauses e = some r) (h : UniformModFour e.2) :
    UniformModFour r.2 := by
  obtain ⟨p,mem,chosen⟩ := next_witness hit
  rw [(rewrite_read chosen).1]
  exact normalize_uniform_mod_four (raw_rewrite_uniform (Nat.ne_of_lt (candidate_spec.mp mem).2.2) clauses e h)

end PairBoundary.Summary

#print axioms normalize_uniform_mod_four
#print axioms TripleBoundary.integral_of_lift
#print axioms TripleBoundary.scale_of_uniform
#print axioms TripleBoundary.raw_rewrite_uniform
#print axioms TripleBoundary.next_dilation
#print axioms PairBoundary.Summary.next_uniform

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover
