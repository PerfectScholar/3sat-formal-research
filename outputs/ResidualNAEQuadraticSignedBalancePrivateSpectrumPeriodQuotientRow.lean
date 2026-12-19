import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnClosure
import ResidualClosedComponentWords
import ResidualAffineObservationRankPrivateGroupReadingsNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientRow

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments assignments_of_fits)
set_option maxHeartbeats 2000000

def signature (g : Equations) (a : Nat→Bool) : List Bool := evaluations g a

theorem signature_length (g : Equations) (a : Nat→Bool) : (signature g a).length=g.length := List.length_map _

/-- The complete period equations are sufficient to read a row. Equal
    observations are exactly translations lying in its period space. -/
theorem fibre_exact (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (a b : Nat→Bool)
    (same : signature (Learn.close cap r) a=signature (Learn.close cap r) b) :
    Direction.Holds a r↔Direction.Holds b r := by
  let g := Learn.close cap r
  let m := (TallyProject.names r.1).filter fun x=>a x ^^ b x
  have on (x : Nat) (used : x∈TallyProject.names r.1) :
      m.contains x=Quotient.shift a b x := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filter]
    simp [used,Quotient.shift,Bool.add_eq_xor]
  have good := Learn.close_good cap r valid
  have board : g.Holds (Quotient.shift a b) := (equal_evaluations g good.1 a b).mp same
  have validMask : g.Holds m.contains := by
    intro e em
    have eq : e.vars.map m.contains=e.vars.map (Quotient.shift a b) :=
      List.map_congr_left (fun x xm=>on x ((good.2.2.1 e em).2 xm))
    unfold AffineEquation.Holds
    rw [eq]
    exact board e em
  have stable := (Learn.close_exact cap r valid m).mp validMask
  have read : Gram.read (flipModel m a) r.1=Gram.read b r.1 := by
    apply TallyProject.read_agree
    intro p pm
    rw [flipModel,on p.1 (List.mem_map_of_mem pm),Quotient.shift,Bool.add_eq_xor]
    cases a p.1 <;> cases b p.1 <;> rfl
  exact (stable a).trans (by unfold Direction.Holds; rw [read])

def withBits (g : Equations) (bs : List Bool) : Equations :=
  (g.zip bs).map fun p=>⟨p.1.vars,p.2⟩

theorem with_bits_length (g : Equations) (bs : List Bool) (len : bs.length=g.length) :
    (withBits g bs).length=g.length := by simp [withBits,len]

theorem with_bits_exact (g : Equations) (bs : List Bool) (len : bs.length=g.length) (a : Nat→Bool) :
    (withBits g bs).Holds a↔signature g a=bs := by
  induction g generalizing bs with
  | nil =>
    have empty := List.length_eq_zero_iff.mp len
    subst bs
    simp [withBits,signature,evaluations,AffineSystem.Holds]
  | cons e g ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have tail : bs.length=g.length := Nat.succ.inj len
      change AffineSystem.Holds (⟨e.vars,b⟩::withBits g bs) a↔linear e.vars a::signature g a=b::bs
      rw [List.cons.injEq,AffineSystem.Holds,List.forall_mem_cons]
      exact and_congr Iff.rfl (ih bs tail)

def zeroModel (g : Equations) : Mask :=
  ((SignedAffineStamps.analyze g).2.filter fun p=>p.2.rhs).map Prod.fst

theorem zero_model_exact (g : Equations) (live : XORSAT.Satisfiable g) :
    g.Holds (zeroModel g).contains := by
  have yes := (SignedAffineStamps.analyze_live g).mpr live
  let bits := (XORSAT.labels g).map fun _=>false
  obtain ⟨a,fit,read⟩ := SignedAffineStamps.seed_model g yes (show bits.length=(XORSAT.labels g).length from List.length_map _)
  have sumZero (ns : List Nat) : (ns.map fun _=>false).sum=false := by
    induction ns with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
  have values (v : Nat) (used : v∈XORSAT.labels g) :
      (SignedAffineStamps.stamp (SignedAffineStamps.certificate g).1 (XORSAT.labels g) v).2.rhs=a v := by
    have eq := read v used
    unfold bits at eq
    rw [AffineSharedElimination.residual,Readout.dot_support,sumZero,show (false:Bool)=0 from rfl,zero_add] at eq
    exact eq
  have membership (v : Nat) (used : v∈XORSAT.labels g) : (zeroModel g).contains v=a v := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,zeroModel]
    constructor
    · intro got
      obtain ⟨p,pm,eq⟩ := List.mem_map.mp got
      obtain ⟨listed,bit⟩ := List.mem_filter.mp pm
      change p∈(XORSAT.labels g).map (SignedAffineStamps.stamp (SignedAffineStamps.certificate g).1 (XORSAT.labels g)) at listed
      obtain ⟨x,xm,rfl⟩ := List.mem_map.mp listed
      change x=v at eq
      subst x
      exact (values v used).symm.trans bit
    · intro bit
      let p := SignedAffineStamps.stamp (SignedAffineStamps.certificate g).1 (XORSAT.labels g) v
      exact List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨List.mem_map_of_mem used,(values v used).trans bit⟩,rfl⟩
  intro e em
  have eq := List.map_congr_left (l:=e.vars) (fun v vm=>membership v (XORSAT.mem_labels.mpr ⟨e,em,vm⟩))
  change (e.vars.map (zeroModel g).contains).sum=e.rhs
  rw [eq]
  exact fit e em

def representative (g : Equations) (bs : List Bool) : Mask :=
  zeroModel (withBits g bs)

theorem representative_exact (g : Equations) (bs : List Bool) (full : Learn.Full g) (len : bs.length=g.length) :
    signature g (representative g bs).contains=bs := by
  obtain ⟨a,read⟩ := full bs len
  exact (with_bits_exact g bs len _).mp (zero_model_exact _ ⟨a,(with_bits_exact g bs len a).mpr read⟩)

def permitted (r : TallyRow) (g : Equations) (bs : List Bool) : Bool :=
  r.2.contains (Gram.read (representative g bs).contains r.1)

theorem permitted_exact (cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (a : Nat→Bool) :
    permitted r (Learn.close cap r) (signature (Learn.close cap r) a)=true↔Direction.Holds a r := by
  let g := Learn.close cap r
  have actual := representative_exact g (signature g a) (Learn.close_good cap r valid).2.1 (signature_length g a)
  exact List.contains_iff_mem.trans (fibre_exact cap r valid _ _ actual)

def words (k : Nat) (g : Equations) : List (List Bool) := assignments k (List.range g.length)

theorem words_exact (k : Nat) (g : Equations) (fits : g.length≤k) (bs : List Bool) :
    bs∈words k g↔bs.length=g.length := by
  rw [words,assignments_of_fits (by simp; exact fits),mem_bitWords,List.length_range]

def denials (k : Nat) (r : TallyRow) (g : Equations) : List Equations :=
  ((words k g).filter (fun bs=> !permitted r g bs)).map (withBits g)

theorem denials_exact (k cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r)
    (fits : (Learn.close cap r).length≤k) (a : Nat→Bool) :
    (∀ d∈denials k r (Learn.close cap r),¬d.Holds a)↔Direction.Holds a r := by
  let g := Learn.close cap r
  constructor
  · intro all
    by_contra no
    let bs := signature g a
    have bm : bs∈words k g := (words_exact k g fits bs).mpr (signature_length g a)
    have denied : permitted r g bs=false := Bool.eq_false_iff.mpr
      (fun yes=>no ((permitted_exact cap r valid a).mp yes))
    have dm : withBits g bs∈denials k r g := List.mem_map_of_mem (List.mem_filter.mpr ⟨bm,by simp [denied]⟩)
    exact all _ dm ((with_bits_exact g bs (signature_length g a) a).mpr rfl)
  · intro fit d dm rejected
    obtain ⟨bs,bm,rfl⟩ := List.mem_map.mp dm
    obtain ⟨inWords,denied⟩ := List.mem_filter.mp bm
    have len := (words_exact k g fits bs).mp inWords
    have eq := (with_bits_exact g bs len a).mp rejected
    rw [←eq] at denied
    have yes := (permitted_exact cap r valid a).mpr fit
    simp [g,yes] at denied

def compile (k cap : Nat) (r : TallyRow) : Option (List Equations) :=
  let g := Learn.close cap r
  if g.length≤k then some (denials k r g) else none

theorem compile_exact (k cap : Nat) (r : TallyRow) (valid : TallyProject.Valid cap r) (ds : List Equations)
    (hit : compile k cap r=some ds) (a : Nat→Bool) :
    (∀ d∈ds,¬d.Holds a)↔Direction.Holds a r := by
  unfold compile at hit
  dsimp only at hit
  split at hit
  · rename_i fits
    obtain rfl := Option.some.inj hit
    exact denials_exact k cap r valid fits a
  · contradiction

theorem compile_count (k cap : Nat) (r : TallyRow) (ds : List Equations) (hit : compile k cap r=some ds) :
    ds.length≤2^k ∧ ∀ d∈ds,d.length≤k := by
  unfold compile at hit
  dsimp only at hit
  split at hit
  · rename_i fit
    obtain rfl := Option.some.inj hit
    let g := Learn.close cap r
    have count : (words k g).length=2^g.length := by
      unfold words
      rw [ClosedComponentSqueeze.assignments_count (by simpa using fit),List.length_range]
    constructor
    · unfold denials
      exact (List.length_map _).le.trans ((List.length_filter_le _ _).trans (count.le.trans (Nat.pow_le_pow_right (by decide) fit)))
    · intro d dm
      obtain ⟨bs,bm,rfl⟩ := List.mem_map.mp dm
      rw [with_bits_length g bs ((words_exact k g fit bs).mp (List.mem_filter.mp bm).1)]
      exact fit
  · contradiction

#print axioms fibre_exact
#print axioms with_bits_exact
#print axioms zero_model_exact
#print axioms representative_exact
#print axioms permitted_exact
#print axioms compile_exact
#print axioms compile_count

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientRow

