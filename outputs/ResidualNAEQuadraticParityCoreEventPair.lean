import ResidualNAEQuadraticParityCoreTraceNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations pins_hold)

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def invert (p : Pin) : Pin := (p.1,!p.2)

def pattern (ps : Pins) (p : Pin) : Pins := invert p::without ps p

theorem pattern_for_one (a : Nat→Bool) (ps : Pins)
    (h : badCount (badPin a) ps=1) :
    ∃ p∈ps,(equations (pattern ps p)).Holds a := by
  obtain ⟨p,e⟩ := List.length_eq_one_iff.mp h
  have pm : p∈ps.filter (badPin a) := by rw [e]; simp
  obtain ⟨inside,bad⟩ := List.mem_filter.mp pm
  refine ⟨p,inside,(pins_hold _ _).mpr ?_⟩
  intro q qm
  rcases List.mem_cons.mp qm with rfl | tail
  · change edgeBit a p.1= !p.2
    change (edgeBit a p.1 != p.2)=true at bad
    cases h : edgeBit a p.1 <;> cases j : p.2 <;> simp [h,j] at bad ⊢
  · obtain ⟨qm,ne⟩ := List.mem_filter.mp tail
    by_contra wrong
    have qb : badPin a q=true := bne_iff_ne.mpr wrong
    have used : q∈ps.filter (badPin a) := List.mem_filter.mpr ⟨qm,qb⟩
    rw [e] at used
    have same := List.mem_singleton.mp used
    simp [same] at ne

def pairCheck (base ps qs : Pins) : Bool :=
  ps.any (fun p=>qs.any (fun q=>XORSAT.solve (equations (base++pattern ps p++pattern qs q))))

theorem pair_necessary (a : Nat→Bool) (base ps qs : Pins)
    (fit : (equations base).Holds a)
    (one : badCount (badPin a) ps=1) (two : badCount (badPin a) qs=1) :
    pairCheck base ps qs=true := by
  obtain ⟨p,pm,pfit⟩ := pattern_for_one a ps one
  obtain ⟨q,qm,qfit⟩ := pattern_for_one a qs two
  apply List.any_eq_true.mpr
  refine ⟨p,pm,List.any_eq_true.mpr ⟨q,qm,?_⟩⟩
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨a,(pins_hold _ _).mpr ?_⟩
  intro r rm
  rcases List.mem_append.mp rm with first | third
  · rcases List.mem_append.mp first with left | right
    · exact (pins_hold _ _).mp fit r left
    · exact (pins_hold _ _).mp pfit r right
  · exact (pins_hold _ _).mp qfit r third

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev X := encPair Ps (encPair Ps Ps)
private abbrev Y := encPair X P
private abbrev Z := encPair Y P

theorem pattern_poly : ComputableInPolyTime (fun p : Pins×Pin=>pattern p.1 p.2) (encPair Ps P) Ps :=
  cons' ((snd Ps P).fst'.prod (bool_not.comp (snd Ps P).snd')) without_poly

theorem pair_poly : ComputableInPolyTime (fun p : Pins×Pins×Pins=>pairCheck p.1 p.2.1 p.2.2) X B := by
  let src := (fst Y P).fst'
  let p := (fst Y P).snd'
  let q := snd Y P
  let left := pattern_poly.comp (src.snd'.fst'.prod p)
  let right := pattern_poly.comp (src.snd'.snd'.prod q)
  let combined := listAppend' (listAppend' src.fst' left) right
  let test := pins_solver_poly.comp combined
  have inner : ComputableInPolyTime (fun x : (Pins×Pins×Pins)×Pin=>
      x.1.2.2.any (fun q=>XORSAT.solve (equations (x.1.1++pattern x.1.2.1 x.2++pattern x.1.2.2 q)))) Y B :=
    anyWithInput (test:=fun (x : (Pins×Pins×Pins)×Pin) q=>
      XORSAT.solve (equations (x.1.1++pattern x.1.2.1 x.2++pattern x.1.2.2 q))) (fst X P).snd'.snd' test
  exact anyWithInput (test:=fun (x : Pins×Pins×Pins) p=>
    x.2.2.any (fun q=>XORSAT.solve (equations (x.1++pattern x.2.1 p++pattern x.2.2 q))))
    (snd Ps (encPair Ps Ps)).fst' inner

#print axioms pattern_for_one
#print axioms pair_necessary
#print axioms pair_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace
