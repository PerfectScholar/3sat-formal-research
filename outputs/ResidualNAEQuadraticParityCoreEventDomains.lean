import ResidualNAEQuadraticParityCoreEventPair

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations pins_hold)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

/-- This version inverts one occurrence, retaining any equal occurrences.
    Selecting a repeated pin therefore creates an inconsistent pattern. -/
def patternOnce (ps : Pins) (p : Pin) : Pins := invert p::ps.erase p

abbrev Domain := List Pins
abbrev Domains := List Domain

def domain (ps : Pins) : Domain := ps.map (patternOnce ps)

def domains (es : List Event) : Domains := es.map (fun e=>domain e.2)

def HoldsDomains (a : Nat→Bool) (ds : Domains) : Prop :=
  ∀ d∈ds,∃ p∈d,(equations p).Holds a

theorem invert_holds_iff (a : Nat→Bool) (p : Pin) :
    edgeBit a (invert p).1=(invert p).2↔badPin a p=true := by
  change edgeBit a p.1= !p.2↔(edgeBit a p.1 != p.2)=true
  cases edgeBit a p.1 <;> cases p.2 <;> decide

theorem pattern_once_iff (a : Nat→Bool) (ps : Pins) (p : Pin) :
    (equations (patternOnce ps p)).Holds a↔
      badPin a p=true ∧ ∀ q∈ps.erase p,badPin a q=false := by
  rw [pins_hold]
  constructor
  · intro fits
    refine ⟨(invert_holds_iff a p).mp (fits _ List.mem_cons_self),?_⟩
    intro q qm
    have eq := fits q (List.mem_cons_of_mem _ qm)
    simp [badPin,eq]
  · rintro ⟨bad,rest⟩ q qm
    rcases List.mem_cons.mp qm with rfl | tail
    · exact (invert_holds_iff a p).mpr bad
    · simpa [badPin] using rest q tail

private theorem filter_count (a : Nat→Bool) (ps : Pins) (p : Pin) (pm : p∈ps) (bad : badPin a p=true) :
    badCount (badPin a) ps=1+badCount (badPin a) (ps.erase p) := by
  have eq := ((List.perm_cons_erase pm).filter (badPin a)).length_eq
  simp only [List.filter_cons,bad,ite_true,List.length_cons] at eq
  change badCount (badPin a) ps=badCount (badPin a) (ps.erase p)+1 at eq
  omega

theorem domain_exact (a : Nat→Bool) (ps : Pins) :
    badCount (badPin a) ps=1↔∃ q∈domain ps,(equations q).Holds a := by
  constructor
  · intro one
    obtain ⟨p,e⟩ := List.length_eq_one_iff.mp one
    have pm : p∈ps.filter (badPin a) := by rw [e]; simp
    obtain ⟨inside,bad⟩ := List.mem_filter.mp pm
    have count := filter_count a ps p inside bad
    have empty : (ps.erase p).filter (badPin a)=[] := List.length_eq_zero_iff.mp (by unfold badCount at count one; omega)
    refine ⟨patternOnce ps p,List.mem_map_of_mem inside,(pattern_once_iff a ps p).mpr ⟨bad,?_⟩⟩
    intro q qm
    cases qb : badPin a q with
    | false => rfl
    | true =>
      have used : q∈(ps.erase p).filter (badPin a) := List.mem_filter.mpr ⟨qm,qb⟩
      rw [empty] at used
      contradiction
  · rintro ⟨q,qm,fit⟩
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp qm
    obtain ⟨bad,rest⟩ := (pattern_once_iff a ps p).mp fit
    have empty : (ps.erase p).filter (badPin a)=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x xm
      obtain ⟨xm,yes⟩ := List.mem_filter.mp xm
      rw [rest x xm] at yes
      contradiction
    have count := filter_count a ps p pm bad
    simpa [badCount,empty] using count

theorem domains_exact (a : Nat→Bool) (es : List Event) :
    (∀ e∈es,badCount (badPin a) e.2=1)↔HoldsDomains a (domains es) := by
  constructor
  · intro all d dm
    obtain ⟨e,em,rfl⟩ := List.mem_map.mp dm
    exact (domain_exact a e.2).mp (all e em)
  · intro held e em
    exact (domain_exact a e.2).mpr (held _ (List.mem_map_of_mem em))

theorem assess_valid (cs : Capacities) (g : valid cs) : valid (assess cs).2 := by
  have inv (i : Nat) : valid (ParityCore.tick^[i] (0,cs)).2 := by
    induction i with
    | zero => exact g
    | succ i ih => rw [Function.iterate_succ_apply']; exact tick_valid ih
  exact inv cs.length

theorem residual_zero_iff (a : Nat→Bool) (cs : Capacities) (g : valid cs) :
    cost (badPin a) cs=0↔(equations (cs.map Prod.fst)).Holds a := by
  induction cs with
  | nil => simp [cost,equations,AffineSystem.Holds]
  | cons r rs ih =>
    have pos := g r List.mem_cons_self
    have eq := ih (fun q qm=>g q (List.mem_cons_of_mem _ qm))
    rw [pins_hold] at eq ⊢
    change (if badPin a r.1 then r.2 else 0)+cost (badPin a) rs=0↔_
    rw [Nat.add_eq_zero_iff,eq]
    simp only [List.map_cons,List.forall_mem_cons]
    cases h : badPin a r.1
    · simp [badPin] at *
      tauto
    · have wrong : edgeBit a r.1.1≠r.1.2 := bne_iff_ne.mp h
      simp [wrong,Nat.ne_of_gt pos]

def compatible (base p q : Pins) : Bool :=
  XORSAT.solve (equations (base++p++q))

theorem compatible_of_fit (a : Nat→Bool) (base p q : Pins)
    (b : (equations base).Holds a) (l : (equations p).Holds a) (r : (equations q).Holds a) :
    compatible base p q=true := by
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨a,(pins_hold _ _).mpr ?_⟩
  intro x xm
  rcases List.mem_append.mp xm with first | right
  · rcases List.mem_append.mp first with inBase | left
    · exact (pins_hold _ _).mp b x inBase
    · exact (pins_hold _ _).mp l x left
  · exact (pins_hold _ _).mp r x right

def supports (base : Pins) (d : Domain) (p : Pins) : Bool := d.any (compatible base p)

def pairDomain (base : Pins) (d t : Domain) : Bool := d.any (supports base t)

def pairwise (base : Pins) (ds : Domains) : Bool :=
  ds.all (fun d=>ds.all (pairDomain base d))

theorem pairwise_necessary (a : Nat→Bool) (base : Pins) (ds : Domains)
    (fit : (equations base).Holds a) (all : HoldsDomains a ds) : pairwise base ds=true := by
  apply List.all_eq_true.mpr
  intro d dm
  apply List.all_eq_true.mpr
  intro t tm
  obtain ⟨p,pm,pfit⟩ := all d dm
  obtain ⟨q,qm,qfit⟩ := all t tm
  exact List.any_eq_true.mpr ⟨p,pm,List.any_eq_true.mpr ⟨q,qm,compatible_of_fit a base p q fit pfit qfit⟩⟩

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
abbrev encDomain := encList Ps
abbrev encDomains := encList encDomain
private abbrev D := encDomain
private abbrev Ds := encDomains

theorem erase_pin_poly : ComputableInPolyTime (fun p : Pins×Pin=>p.1.erase p.2) (encPair Ps P) Ps := by
  let X := encPair Ps P
  let J := encPair P U
  let env := fst X J
  let loc := snd X J
  have indices := (zipIdx P).comp (fst Ps P)
  have found := findWithInput (test:=fun (p : Pins×Pin) q=>q.1==p.2)
    indices (beq loc.fst' env.snd')
  have rest := listAppend' (listTakeWithInput env.fst' loc.snd')
    (listDropWithInput env.fst' (unary_add' loc.snd' (const 1)))
  refine (optionElimWithInput (body:=fun p q=>p.1.take q.2++p.1.drop (q.2+1))
    found (fst Ps P) rest).of_enc_eq ?_
  intro p
  simp only [Function.comp_def]
  rw [List.erase_eq_eraseIdx,List.idxOf?,List.findIdx?_eq_fst_find?_zipIdx]
  cases p.1.zipIdx.find? (fun q=>q.1==p.2) with
  | none => rfl
  | some loc => simp only [Option.elim_some,Option.map_some,List.eraseIdx_eq_take_drop_succ]

theorem pattern_once_poly : ComputableInPolyTime (fun p : Pins×Pin=>patternOnce p.1 p.2) (encPair Ps P) Ps :=
  cons' ((snd Ps P).fst'.prod (bool_not.comp (snd Ps P).snd')) erase_pin_poly

theorem domain_poly : ComputableInPolyTime domain Ps D :=
  mapWithInput (f:=fun ps p=>patternOnce ps p) id' pattern_once_poly

theorem domains_poly : ComputableInPolyTime domains encEvents Ds :=
  map (domain_poly.comp (snd N Ps))

theorem compatible_poly : ComputableInPolyTime (fun p : Pins×Pins×Pins=>compatible p.1 p.2.1 p.2.2)
    (encPair Ps (encPair Ps Ps)) B := by
  let front := fst Ps (encPair Ps Ps)
  let tail := snd Ps (encPair Ps Ps)
  exact pins_solver_poly.comp (listAppend' (listAppend' front tail.fst') tail.snd')

theorem supports_poly : ComputableInPolyTime (fun p : Pins×Domain×Pins=>supports p.1 p.2.1 p.2.2)
    (encPair Ps (encPair D Ps)) B := by
  let X := encPair Ps (encPair D Ps)
  let src := fst X Ps
  let args := src.fst'.prod (src.snd'.snd'.prod (snd X Ps))
  exact anyWithInput (test:=fun (p : Pins×Domain×Pins) q=>compatible p.1 p.2.2 q)
    (snd Ps (encPair D Ps)).fst' (compatible_poly.comp args)

theorem pair_domain_poly : ComputableInPolyTime (fun p : Pins×Domain×Domain=>pairDomain p.1 p.2.1 p.2.2)
    (encPair Ps (encPair D D)) B := by
  let X := encPair Ps (encPair D D)
  let src := fst X Ps
  let args := src.fst'.prod (src.snd'.snd'.prod (snd X Ps))
  exact anyWithInput (test:=fun (p : Pins×Domain×Domain) q=>supports p.1 p.2.2 q)
    (snd Ps (encPair D D)).fst' (supports_poly.comp args)

theorem pairwise_poly : ComputableInPolyTime (fun p : Pins×Domains=>pairwise p.1 p.2)
    (encPair Ps Ds) B := by
  let X := encPair Ps Ds
  let Y := encPair X D
  let src := (fst Y D).fst'
  let args := src.fst'.prod ((fst Y D).snd'.prod (snd Y D))
  have inner := allWithInput (test:=fun (p : (Pins×Domains)×Domain) q=>pairDomain p.1.1 p.2 q)
    (fst X D).snd' (pair_domain_poly.comp args)
  exact allWithInput (test:=fun (p : Pins×Domains) d=>p.2.all (pairDomain p.1 d))
    (snd Ps Ds) inner

#print axioms domain_exact
#print axioms domains_exact
#print axioms residual_zero_iff
#print axioms pairwise_necessary
#print axioms domains_poly
#print axioms pairwise_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace
