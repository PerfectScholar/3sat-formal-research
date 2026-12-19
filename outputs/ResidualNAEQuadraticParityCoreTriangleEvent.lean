import ResidualNAEQuadraticParityCoreEventDomains

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev SignedTriple := Literal Nat×Literal Nat×Literal Nat

def edgePin (l q : Literal Nat) : Pin := ((l.1,q.1),l.2==q.2)

def trianglePins (r : SignedTriple) : List Pin :=
  [edgePin r.1 r.2.1,edgePin r.2.1 r.2.2,edgePin r.2.2 r.1]

def mixedTriple (a : Nat→Bool) (r : SignedTriple) : Prop :=
  ¬(r.1.eval a=r.2.1.eval a ∧ r.2.1.eval a=r.2.2.eval a)

theorem edge_bad (a : Nat→Bool) (l q : Literal Nat) :
    badPin a (edgePin l q)= (l.eval a==q.eval a) := by
  rcases l with ⟨x,s⟩
  rcases q with ⟨y,t⟩
  cases s <;> cases t <;> cases hx : a x <;> cases hy : a y <;>
    simp [badPin,edgePin,edgeBit,Literal.eval,hx,hy]

theorem triangle_one_iff (a : Nat→Bool) (r : SignedTriple) :
    badCount (badPin a) (trianglePins r)=1↔mixedTriple a r := by
  unfold badCount trianglePins mixedTriple
  simp only [List.filter_cons,List.filter_nil,edge_bad]
  cases r.1.eval a <;> cases r.2.1.eval a <;> cases r.2.2.eval a <;> simp

def triangleDomains (rs : List SignedTriple) : Domains :=
  rs.map (fun r=>domain (trianglePins r))

theorem triangle_domains_exact (a : Nat→Bool) (rs : List SignedTriple) :
    HoldsDomains a (triangleDomains rs)↔∀ r∈rs,mixedTriple a r := by
  constructor
  · intro all r rm
    exact (triangle_one_iff a r).mp ((domain_exact a _).mpr (all _ (List.mem_map_of_mem rm)))
  · intro all d dm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp dm
    exact (domain_exact a _).mp ((triangle_one_iff a r).mpr (all r rm))

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev T := encPair L (encPair L L)
private abbrev P := encPin
private abbrev Ps := encPins

theorem edge_pin_poly : ComputableInPolyTime (fun p : Literal Nat×Literal Nat=>edgePin p.1 p.2)
    (encPair L L) P :=
  ((fst L L).fst'.prod (snd L L).fst').prod (beq (fst L L).snd' (snd L L).snd')

theorem triangle_pins_poly : ComputableInPolyTime trianglePins T Ps := by
  let x := fst L (encPair L L)
  let y := (snd L (encPair L L)).fst'
  let z := (snd L (encPair L L)).snd'
  let a := edge_pin_poly.comp (x.prod y)
  let b := edge_pin_poly.comp (y.prod z)
  let c := edge_pin_poly.comp (z.prod x)
  exact cons' a (cons' b (cons' c (const [])))

theorem triangle_domains_poly : ComputableInPolyTime triangleDomains (encList T) encDomains :=
  map (domain_poly.comp triangle_pins_poly)

#print axioms triangle_one_iff
#print axioms triangle_domains_exact
#print axioms triangle_domains_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace
