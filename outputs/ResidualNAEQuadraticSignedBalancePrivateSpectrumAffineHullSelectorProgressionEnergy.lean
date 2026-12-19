import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorProgression

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow TallyState)
open Gram (Vector)
open Iteration (Feasible evalInteger evalInteger_exact)
open Factor (factoredVector factored_read sums_exact paintBits paint_bits_old paint_bits_decode paint_bits_selector)
set_option maxHeartbeats 2500000

def row (i : Nat) (r : TallyRow) : List Vector :=
  match recognize r.2 with
  | none=>Factor.compactRow i r
  | some c=>[factoredVector i r c]

theorem row_sound (i : Nat) (r : TallyRow) (a : Nat→Bool)
    (fit : ∀ v∈row i r,Gram.read a v=0) : Direction.Holds (readOld a) r := by
  cases h : recognize r.2 with
  | none => exact Factor.compact_row_sound i r a (by simpa [row,h] using fit)
  | some code =>
    obtain ⟨b,ws⟩ := code
    have zero := fit (factoredVector i r (b,ws)) (by simp [row,h])
    have eq := (factored_read i r b ws a).mp zero
    exact ((recognize_exact r.2 b ws h).1 _).mpr ((sums_exact b ws _).mpr ⟨_,eq⟩)

theorem row_complete (i : Nat) (r : TallyRow) (a : Nat→Bool) (fit : Direction.Holds a r) :
    ∃ bits : Nat→Bool,∀ g : Nat→Nat→Bool,g i=bits→
      ∀ v∈row i r,Gram.read (paintBits a g) v=0 := by
  cases h : recognize r.2 with
  | none => simpa [row,h] using Factor.compact_row_complete i r a fit
  | some code =>
    obtain ⟨b,ws⟩ := code
    obtain ⟨bits,eq⟩ := (sums_exact b ws _).mp (((recognize_exact r.2 b ws h).1 _).mp fit)
    refine ⟨bits,fun g chosen v vm=>?_⟩
    have same : v=factoredVector i r (b,ws) := by simpa [row,h] using vm
    rw [same,factored_read,paint_bits_old]
    simpa [paint_bits_decode,paint_bits_selector,chosen] using eq

def vectors (s : TallyState) : List Vector :=
  (baseRows s).zipIdx.flatMap fun p=>row p.2 p.1

theorem vectors_exact (s : TallyState) :
    (∃ a : Nat→Bool,∀ v∈vectors s,Gram.read a v=0)↔∃ a,Direction.Models s a := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨readOld a,(base_exact s _).mp ?_⟩
    intro r rm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp rm
    apply row_sound i r a
    intro v vm
    exact fit v (List.mem_flatMap.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr hi,vm⟩)
  · rintro ⟨a,fit⟩
    have rowChoice (i : Nat) : ∃ bits : Nat→Bool,∀ g : Nat→Nat→Bool,g i=bits→
        ∀ r : TallyRow,(r,i)∈(baseRows s).zipIdx→
        ∀ v∈row i r,Gram.read (paintBits a g) v=0 := by
      cases hi : (baseRows s)[i]? with
      | none =>
        refine ⟨fun _=>false,fun g chosen r rm=>?_⟩
        have eq := List.mem_zipIdx_iff_getElem?.mp rm
        rw [hi] at eq
        contradiction
      | some r =>
        have rm := List.mem_iff_getElem?.mpr ⟨i,hi⟩
        obtain ⟨bits,proof⟩ := row_complete i r a ((base_exact s a).mpr fit r rm)
        refine ⟨bits,fun g chosen r' used=>?_⟩
        have same := List.mem_zipIdx_iff_getElem?.mp used
        rw [hi] at same
        obtain rfl := Option.some.inj same
        exact proof g chosen
    classical
    let g : Nat→Nat→Bool := fun i=>Classical.choose (rowChoice i)
    refine ⟨paintBits a g,fun v vm=>?_⟩
    obtain ⟨p,pm,inside⟩ := List.mem_flatMap.mp vm
    exact Classical.choose_spec (rowChoice p.2) g rfl p.1 pm v inside

def raw (s : TallyState) : Energy := (-diagonal (vectors s),edges (vectors s))

def compiled (s : TallyState) : Energy := Budget.normalize (raw s)

theorem raw_exact (s : TallyState) : Feasible (raw s)↔∃ a,Direction.Models s a := by
  have pointwise (a : Nat→Bool) : energyCost a (raw s).2≤((raw s).1:ℚ)↔
      ∀ v∈vectors s,Gram.read a v=0 := by
    rw [←evalInteger_exact,←squares_zero]
    have eq := total_read (vectors s) a
    change (evalInteger (edges (vectors s)) a:ℚ)≤((-diagonal (vectors s):Int):ℚ)↔_
    exact_mod_cast (show evalInteger (edges (vectors s)) a≤-diagonal (vectors s)↔_ by omega)
  exact (exists_congr pointwise).trans (vectors_exact s)

theorem compiled_exact (s : TallyState) : Feasible (compiled s)↔∃ a,Direction.Models s a :=
  (exists_congr (fun a=>Budget.normalize_exact a (raw s))).trans (raw_exact s)

theorem row_count (i : Nat) (r : TallyRow) (b : Int) (ws : Factor.Domain) (h : recognize r.2=some (b,ws)) :
    (row i r).length=1 ∧
      ((row i r).map List.length).sum=r.1.length+(r.2.dedup.length-1).size+1 := by
  simp [row,h,factoredVector,fixedVector,sourceWeights,negativeWeights,entries,Nat.add_assoc,(recognize_exact r.2 b ws h).2]

def decide (k : Nat) (s : TallyState) : Option Bool :=
  AffineHull.Centered.Restriction.oracle k (compiled s)

theorem decide_exact (k : Nat) (s : TallyState) (b : Bool) (hit : decide k s=some b) :
    b=true↔∃ a,Direction.Models s a :=
  (AffineHull.Centered.Restriction.oracle_exact k _ b hit).trans (compiled_exact s)

#print axioms row_sound
#print axioms row_complete
#print axioms vectors_exact
#print axioms compiled_exact
#print axioms row_count
#print axioms decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Progression

