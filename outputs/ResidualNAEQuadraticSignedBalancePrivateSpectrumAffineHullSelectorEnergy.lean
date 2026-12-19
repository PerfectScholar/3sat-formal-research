import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelector

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector)
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open Iteration (Feasible evalInteger evalInteger_exact)
set_option maxHeartbeats 2200000

def vectors (s : TallyState) : List Vector :=
  (baseRows s).zipIdx.flatMap fun p=>rowVectors p.2 p.1

def choose (s : TallyState) (a : Nat→Bool) (i : Nat) : Nat :=
  let r := (baseRows s).getD i ([],[])
  r.2.dedup.idxOf (Gram.read a r.1)

theorem choose_correct (s : TallyState) (a : Nat→Bool) (r : TallyRow) (i : Nat) (listed : (r,i)∈(baseRows s).zipIdx) :
    choose s a i=r.2.dedup.idxOf (Gram.read a r.1) := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp listed)
  unfold choose
  rw [List.getD_eq_getElem _ _ hi,eq]

theorem vectors_exact (s : TallyState) :
    (∃ a : Nat→Bool,∀ v∈vectors s,Gram.read a v=0)↔∃ a,Direction.Models s a := by
  constructor
  · rintro ⟨a,fit⟩
    refine ⟨readOld a,(base_exact s _).mp ?_⟩
    intro r rm
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp rm
    have indexed : (r,i)∈(baseRows s).zipIdx := List.mem_zipIdx_iff_getElem?.mpr atRow
    apply row_vectors_sound i r a
    intro v vm
    exact fit v (List.mem_flatMap.mpr ⟨(r,i),indexed,vm⟩)
  · rintro ⟨a,fit⟩
    refine ⟨paint a (choose s a),?_⟩
    intro v vm
    obtain ⟨p,pm,inside⟩ := List.mem_flatMap.mp vm
    have source : p.1∈baseRows s := List.mem_iff_getElem?.mpr ⟨p.2,List.mem_zipIdx_iff_getElem?.mp pm⟩
    exact row_vectors_complete p.2 p.1 a (choose s a) ((base_exact s a).mpr fit p.1 source)
      (choose_correct s a p.1 p.2 pm) v inside

def edges (vs : List Vector) : List Coupling := vs.flatMap Gram.interactions

def diagonal (vs : List Vector) : Int := (vs.map Gram.diagonal).sum

def squares (vs : List Vector) (a : Nat→Bool) : Int := (vs.map fun v=>(Gram.read a v)^2).sum

theorem total_read (vs : List Vector) (a : Nat→Bool) :
    evalInteger (edges vs) a+diagonal vs=squares vs a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have first := Gram.vector_square a v
    change evalInteger (Gram.interactions v++edges vs) a+(Gram.diagonal v+diagonal vs)=
      (Gram.read a v)^2+squares vs a
    rw [CliqueBalance.Recover.TripleBoundary.eval_append]
    omega

theorem squares_nonnegative (vs : List Vector) (a : Nat→Bool) : 0 ≤ squares vs a := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change 0≤(Gram.read a v)^2+squares vs a
    exact add_nonneg (sq_nonneg _) ih

theorem squares_zero (vs : List Vector) (a : Nat→Bool) :
    squares vs a≤0↔∀ v∈vs,Gram.read a v=0 := by
  induction vs with
  | nil => simp [squares]
  | cons v vs ih =>
    change (Gram.read a v)^2+squares vs a≤0↔_
    have tail := squares_nonnegative vs a
    have head := sq_nonneg (Gram.read a v)
    constructor
    · intro low w wm
      rcases List.mem_cons.mp wm with rfl|old
      · have zero : (Gram.read a w)^2=0 := by omega
        by_contra nz
        have positive := sq_pos_of_ne_zero nz
        omega
      · exact ih.mp (by omega) w old
    · intro all
      rw [all v List.mem_cons_self]
      simp only [zero_pow (by decide : (2:Nat)≠0),zero_add]
      exact ih.mpr (fun w wm=>all w (List.mem_cons_of_mem _ wm))

def raw (s : TallyState) : Energy := (-diagonal (vectors s),edges (vectors s))

theorem raw_exact (s : TallyState) : Feasible (raw s)↔∃ a,Direction.Models s a := by
  have pointwise (a : Nat→Bool) : energyCost a (raw s).2≤((raw s).1:ℚ)↔∀ v∈vectors s,Gram.read a v=0 := by
    rw [←evalInteger_exact,←squares_zero]
    have eq := total_read (vectors s) a
    change (evalInteger (edges (vectors s)) a:ℚ)≤((-diagonal (vectors s):Int):ℚ)↔_
    exact_mod_cast (show evalInteger (edges (vectors s)) a≤-diagonal (vectors s)↔_ by omega)
  exact (exists_congr pointwise).trans (vectors_exact s)

def compiled (s : TallyState) : Energy := Budget.normalize (raw s)

theorem compiled_exact (s : TallyState) : Feasible (compiled s)↔∃ a,Direction.Models s a :=
  (exists_congr (fun a=>Budget.normalize_exact a (raw s))).trans (raw_exact s)

def decideExact (k : Nat) (s : TallyState) : Option Bool :=
  AffineHull.Centered.Restriction.oracle k (compiled s)

theorem decide_exact (k : Nat) (s : TallyState) (b : Bool) (hit : decideExact k s=some b) :
    b=true↔∃ a,Direction.Models s a :=
  (AffineHull.Centered.Restriction.oracle_exact k _ b hit).trans (compiled_exact s)

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (AffineHull.Centered.Restriction.solve k cap s).orElse (fun _=>decideExact k s)

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : AffineHull.Centered.Restriction.solve k cap s with
  | none => exact decide_exact k s b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact AffineHull.Centered.Restriction.solve_exact k cap s valid b h

#print axioms choose_correct
#print axioms vectors_exact
#print axioms total_read
#print axioms squares_zero
#print axioms raw_exact
#print axioms compiled_exact
#print axioms decide_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector
