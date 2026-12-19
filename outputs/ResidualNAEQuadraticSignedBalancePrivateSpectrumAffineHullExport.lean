import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullNative
import ResidualAffineRelativeBasisNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 2400000

def masks (cap : Nat) (r : TallyRow) (anchor : Mask) : List Mask :=
  Period.Learn.generators (Period.Learn.display r (close cap r anchor))

def raw (cap : Nat) (r : TallyRow) (anchor : Mask) : Equations :=
  (masks cap r anchor).map fun m=>Period.Learn.equation (visible r m)

def hull (cap : Nat) (r : TallyRow) (anchor : Mask) : Equations :=
  AffineRelativeBasis.select [] (raw cap r anchor)

theorem hull_compact (cap : Nat) (r : TallyRow) (anchor : Mask) :
    hull cap r anchor=GuardBasis.compact (raw cap r anchor) := by
  have eq := AffineRelativeBasis.compact_append [] (raw cap r anchor)
  simpa [GuardBasis.compact, hull] using eq.symm

theorem raw_zero (cap : Nat) (r : TallyRow) (anchor : Mask) :
    Period.Learn.Homogeneous (raw cap r anchor) := by
  intro e em
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp em
  change ((visible r m).map (fun _=>false)).sum=false
  generalize visible r m=ns
  induction ns with
  | nil => rfl
  | cons v ns ih => rw [List.map_cons,List.sum_cons,ih]; rfl

theorem hull_zero (cap : Nat) (r : TallyRow) (anchor : Mask) :
    Period.Learn.Homogeneous (hull cap r anchor) := by
  rw [hull_compact]
  exact (GuardBasis.compact_exact ..).mpr (raw_zero cap r anchor)

theorem raw_scope (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) :
    Period.Learn.Scoped r (raw cap r anchor) := by
  intro e em
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp em
  exact ⟨valid.1.filter _,fun v vm=>(List.mem_filter.mp vm).1⟩

theorem mask_constant (cap : Nat) (r : TallyRow) (anchor m : Mask) (valid : TallyProject.Valid cap r)
    (mm : m∈masks cap r anchor) : Constant r anchor m := by
  let g := close cap r anchor
  have zero := (close_good cap r anchor valid).1
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mm
  exact (close_exact cap r anchor valid _).mp
    ((Period.Learn.display_holds r g _).mp
      (Period.Learn.generator_model _ (Period.Learn.display_zero r g zero) x))

private theorem zeroRead (f : Mask) : linear f (fun _=>false)=false := by
  induction f with
  | nil => rfl
  | cons v vs ih =>
    change false+linear vs (fun _=>false)=false
    rw [ih]
    rfl

private theorem combine_read_zero (f : Mask) (ms : List Mask)
    (all : ∀ m∈ms,linear f m.contains=false) :
    linear f (Period.Learn.combine ms).contains=false := by
  induction ms with
  | nil => exact zeroRead f
  | cons m ms ih =>
    have eq : (Period.xorMask m (Period.Learn.combine ms)).contains=
        Quotient.shift m.contains (Period.Learn.combine ms).contains := by
      funext v
      rw [Period.xorMask_contains,Quotient.shift,Bool.add_eq_xor]
    change linear f (Period.xorMask m (Period.Learn.combine ms)).contains=false
    rw [eq,Quotient.linear_shift,all m List.mem_cons_self,ih (fun n nm=>all n (List.mem_cons_of_mem _ nm))]
    rfl

theorem generator_read_zero (r : TallyRow) (g : Equations) (zero : Period.Learn.Homogeneous g)
    (f : Mask) (scope : f⊆TallyProject.names r.1)
    (all : ∀ m∈Period.Learn.generators (Period.Learn.display r g),linear f m.contains=false)
    (m : Mask) (fit : g.Holds m.contains) : linear f m.contains=false := by
  let F := Period.Learn.display r g
  have hz := Period.Learn.display_zero r g zero
  have good : linear f (Period.Learn.represent F m).contains=false := by
    apply combine_read_zero
    intro k km
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp km
    cases h : m.contains x with
    | false => exact zeroRead f
    | true => exact all _ (List.mem_map_of_mem xm)
  have fitF := (Period.Learn.display_holds r g m.contains).mpr fit
  have eq : f.map (Period.Learn.represent F m).contains=f.map m.contains :=
    List.map_congr_left fun v vm=>Period.Learn.represent_exact F hz m fitF v (Period.Learn.display_covers r g v (scope vm))
  unfold linear at good ⊢
  rw [←eq]
  exact good

theorem raw_exact (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) (a : Nat→Bool) :
    (raw cap r anchor).Holds a↔∀ m,Constant r anchor m→linear (visible r m) a=false := by
  constructor
  · intro fit m hm
    let f := (TallyProject.names r.1).filter a
    have scope : f⊆TallyProject.names r.1 := fun v vm=>(List.mem_filter.mp vm).1
    have all (n : Mask) (nm : n∈masks cap r anchor) : linear f n.contains=false := by
      have bit := fit (Period.Learn.equation (visible r n)) (List.mem_map_of_mem nm)
      change linear (visible r n) a=false at bit
      rw [←filter_swap]
      exact bit
    have read := generator_read_zero r (close cap r anchor) (close_good cap r anchor valid).1 f scope all m
      ((close_exact cap r anchor valid m).mpr hm)
    rw [visible,filter_swap]
    exact read
  · intro all e em
    obtain ⟨m,mm,rfl⟩ := List.mem_map.mp em
    exact all m (mask_constant cap r anchor m valid mm)

def signed (h : Equations) (anchor : Mask) : Equations :=
  h.map fun e=>⟨e.vars,linear e.vars anchor.contains⟩

theorem signed_exact (h : Equations) (anchor : Mask) (zero : Period.Learn.Homogeneous h) (a : Nat→Bool) :
    (signed h anchor).Holds a↔h.Holds (Quotient.shift a anchor.contains) := by
  simp only [signed,AffineSystem.Holds,List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro em
  have rhs := Period.Learn.homogeneous_rhs h zero e em
  change linear e.vars a=linear e.vars anchor.contains↔linear e.vars (Quotient.shift a anchor.contains)=e.rhs
  rw [Quotient.linear_shift,rhs]
  cases linear e.vars a <;> cases linear e.vars anchor.contains <;> decide

theorem hull_exact (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r) (a : Nat→Bool) :
    (signed (hull cap r anchor) anchor).Holds a↔
      ∀ m,Constant r anchor m→linear (visible r m) a=linear (visible r m) anchor.contains := by
  rw [signed_exact _ _ (hull_zero cap r anchor),hull_compact,GuardBasis.compact_exact,raw_exact cap r anchor valid]
  apply forall_congr'
  intro m
  apply imp_congr_right
  intro hm
  rw [Quotient.linear_shift]
  cases linear (visible r m) a <;> cases linear (visible r m) anchor.contains <;> decide

theorem hull_sound (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (a : Nat→Bool) (live : Direction.Holds a r) : (signed (hull cap r anchor) anchor).Holds a :=
  (hull_exact cap r anchor valid a).mpr fun m hm=>(constant_exact r anchor m).mp hm a live

theorem periods_in_hull (cap : Nat) (r : TallyRow) (anchor : Mask) (valid : TallyProject.Valid cap r)
    (live : Direction.Holds anchor.contains r) (a : Nat→Bool) (fit : (Period.Learn.close cap r).Holds a) :
    (raw cap r anchor).Holds a := by
  let m := (TallyProject.names r.1).filter a
  have agree (v : Nat) (vm : v∈TallyProject.names r.1) : m.contains v=a v := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filter]
    simp [vm]
  have good := Period.Learn.close_good cap r valid
  have maskfit : (Period.Learn.close cap r).Holds m.contains := by
    intro e em
    have eq : e.vars.map m.contains=e.vars.map a :=
      List.map_congr_left fun v vm=>agree v ((good.2.2.1 e em).2 vm)
    unfold AffineEquation.Holds
    rw [eq]
    exact fit e em
  have stable := (Period.Learn.close_exact cap r valid m).mp maskfit
  have shifted : Direction.Holds (Period.flipModel m anchor.contains) r := (stable _).mp live
  apply (raw_exact cap r anchor valid a).mpr
  intro n hn
  have preserved := (constant_exact r anchor n).mp hn _ shifted
  have eq : linear (visible r n) (Period.flipModel m anchor.contains)=
      linear (visible r n) (Quotient.shift anchor.contains a) := by
    unfold linear
    congr 1
    apply List.map_congr_left
    intro v vm
    rw [Period.flipModel,Quotient.shift,Bool.add_eq_xor,agree v (List.mem_filter.mp vm).1]
  rw [eq,Quotient.linear_shift] at preserved
  cases ha : linear (visible r n) a <;> cases hb : linear (visible r n) anchor.contains <;> simp_all

#print axioms hull_compact
#print axioms generator_read_zero
#print axioms raw_exact
#print axioms hull_exact
#print axioms hull_sound
#print axioms periods_in_hull

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull
