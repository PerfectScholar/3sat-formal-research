import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineObservationNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull

open Cslib.Logic.PL Cslib.Complexity
open Direction (TallyRow)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 2400000

def visible (r : TallyRow) (m : Mask) : Mask := (TallyProject.names r.1).filter m.contains

def difference (r : TallyRow) (anchor : Mask) (a : Nat→Bool) : Mask :=
  (TallyProject.names r.1).filter fun v=>a v ^^ anchor.contains v

def Constant (r : TallyRow) (anchor m : Mask) : Prop :=
  ∀ a : Nat→Bool,Direction.Holds a r→(Period.Learn.equation (difference r anchor a)).Holds m.contains

theorem filter_swap (ns : Mask) (p q : Nat→Bool) :
    linear (ns.filter p) q=linear (ns.filter q) p := by
  induction ns with
  | nil => rfl
  | cons v ns ih =>
    cases hp : p v <;> cases hq : q v <;>
      simp [hp,hq,linear] at ih ⊢ <;> rw [ih] <;>
      simp only [show (false:Bool)=0 from rfl,zero_add]

theorem difference_read (r : TallyRow) (anchor m : Mask) (a : Nat→Bool) :
    linear (difference r anchor a) m.contains =
      linear (visible r m) a + linear (visible r m) anchor.contains := by
  rw [difference,filter_swap,visible,←Quotient.linear_shift]
  congr 1

theorem constant_exact (r : TallyRow) (anchor m : Mask) :
    Constant r anchor m↔∀ a,Direction.Holds a r→linear (visible r m) a=linear (visible r m) anchor.contains := by
  unfold Constant
  constructor
  · intro h a fit
    have eq := h a fit
    change linear (difference r anchor a) m.contains=false at eq
    rw [difference_read] at eq
    cases x : linear (visible r m) a <;> cases y : linear (visible r m) anchor.contains <;> simp_all
  · intro h a fit
    change linear (difference r anchor a) m.contains=false
    rw [difference_read,h a fit]
    cases linear (visible r m) anchor.contains <;> rfl

theorem constant_agree (r : TallyRow) (anchor m n : Mask)
    (same : ∀ v∈TallyProject.names r.1,m.contains v=n.contains v) (h : Constant r anchor m) :
    Constant r anchor n := by
  intro a fit
  have old := h a fit
  change ((difference r anchor a).map m.contains).sum=false at old
  change ((difference r anchor a).map n.contains).sum=false
  have eq : (difference r anchor a).map m.contains=(difference r anchor a).map n.contains :=
    List.map_congr_left fun v vm=>same v (List.mem_filter.mp vm).1
  rw [←eq]
  exact old

theorem constant_nil (r : TallyRow) (anchor : Mask) : Constant r anchor [] := by
  intro a fit
  change ((difference r anchor a).map (fun _=>false)).sum=false
  generalize difference r anchor a=ns
  induction ns with
  | nil => rfl
  | cons v ns ih => rw [List.map_cons,List.sum_cons,ih]; rfl

theorem constant_xor (r : TallyRow) (anchor m n : Mask) (hm : Constant r anchor m) (hn : Constant r anchor n) :
    Constant r anchor (Period.xorMask m n) := by
  intro a fit
  have hm' : linear (difference r anchor a) m.contains=false := hm a fit
  have hn' : linear (difference r anchor a) n.contains=false := hn a fit
  change linear (difference r anchor a) (Period.xorMask m n).contains=false
  have eq : (Period.xorMask m n).contains=Quotient.shift m.contains n.contains := by
    funext x
    rw [Period.xorMask_contains,Quotient.shift,Bool.add_eq_xor]
  rw [eq,Quotient.linear_shift,hm',hn']
  rfl

theorem combine_constant (r : TallyRow) (anchor : Mask) (ms : List Mask)
    (all : ∀ m∈ms,Constant r anchor m) : Constant r anchor (Period.Learn.combine ms) := by
  induction ms with
  | nil => exact constant_nil r anchor
  | cons m ms ih =>
    exact constant_xor r anchor m _ (all m List.mem_cons_self) (ih (fun n nm=>all n (List.mem_cons_of_mem _ nm)))

theorem generators_suffice (r : TallyRow) (anchor : Mask) (g : Equations) (zero : Period.Learn.Homogeneous g)
    (all : ∀ m∈Period.Learn.generators (Period.Learn.display r g),Constant r anchor m)
    (m : Mask) (fit : g.Holds m.contains) : Constant r anchor m := by
  let F := Period.Learn.display r g
  have hz := Period.Learn.display_zero r g zero
  have good : Constant r anchor (Period.Learn.represent F m) := by
    apply combine_constant
    intro k km
    obtain ⟨x,xm,rfl⟩ := List.mem_map.mp km
    cases h : m.contains x with
    | false => exact constant_nil r anchor
    | true => exact all _ (List.mem_map_of_mem xm)
  have fitF := (Period.Learn.display_holds r g m.contains).mpr fit
  exact constant_agree r anchor _ m (fun x xm=>Period.Learn.represent_exact F hz m fitF x (Period.Learn.display_covers r g x xm)) good

def opposite (r : TallyRow) (anchor m : Mask) : Bool := !(linear (visible r m) anchor.contains)

def test (cap : Nat) (r : TallyRow) (anchor m : Mask) : Bool :=
  AffineObservation.possible cap r (visible r m) (opposite r anchor m)

theorem test_exact (cap : Nat) (r : TallyRow) (anchor m : Mask) (valid : TallyProject.Valid cap r) :
    test cap r anchor m=true↔¬Constant r anchor m := by
  rw [test,AffineObservation.possible_exact cap r _ _ valid.2,constant_exact]
  simp only [not_forall]
  apply exists_congr
  intro a
  have bit : linear (visible r m) a= !(linear (visible r m) anchor.contains) ↔
    linear (visible r m) a≠linear (visible r m) anchor.contains
  := by cases linear (visible r m) a <;> cases linear (visible r m) anchor.contains <;> decide
  exact ⟨fun ⟨fit,h⟩=>⟨fit,bit.mp h⟩,fun ⟨fit,h⟩=>⟨fit,bit.mpr h⟩⟩

def badMask (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations) : Option Mask :=
  (Period.Learn.generators (Period.Learn.display r g)).find? (test cap r anchor)

theorem bad_none (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations)
    (valid : TallyProject.Valid cap r) (zero : Period.Learn.Homogeneous g)
    (found : badMask cap r anchor g=none) : ∀ m,g.Holds m.contains→Constant r anchor m := by
  apply generators_suffice r anchor g zero
  intro m mm
  have no := List.find?_eq_none.mp found m mm
  by_contra h
  exact no ((test_exact cap r anchor m valid).mpr h)

theorem bad_some (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations)
    (_valid : TallyProject.Valid cap r) (zero : Period.Learn.Homogeneous g)
    (m : Mask) (found : badMask cap r anchor g=some m) : g.Holds m.contains ∧ test cap r anchor m=true := by
  have yes := List.find?_some found
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  exact ⟨(Period.Learn.display_holds r g _).mp
    (Period.Learn.generator_model _ (Period.Learn.display_zero r g zero) x),yes⟩

def observe (cap : Nat) (r : TallyRow) (anchor m : Mask) : Option Mask :=
  (AffineObservation.witness cap r (visible r m) (opposite r anchor m)).map
    fun w=>difference r anchor w.contains

theorem observe_total (cap : Nat) (r : TallyRow) (anchor m : Mask) (yes : test cap r anchor m=true) :
    (observe cap r anchor m).isSome=true := by
  unfold observe
  have live := (AffineObservation.witness_total cap r (visible r m) (opposite r anchor m)).mpr yes
  cases h : AffineObservation.witness cap r (visible r m) (opposite r anchor m) <;> simp_all

theorem observe_some (cap : Nat) (r : TallyRow) (anchor m f : Mask) (valid : TallyProject.Valid cap r)
    (found : observe cap r anchor m=some f) :
    ¬ (Period.Learn.equation f).Holds m.contains ∧
      (∀ n,Constant r anchor n→(Period.Learn.equation f).Holds n.contains) ∧
      f⊆TallyProject.names r.1 ∧ f.Nodup := by
  obtain ⟨w,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨live,bit⟩ := AffineObservation.witness_sound cap r _ _ valid.2 w hit
  refine ⟨?_,fun n h=>h w.contains live,fun v vm=>(List.mem_filter.mp vm).1,?_⟩
  · intro eq
    change linear (visible r m) w.contains= !(linear (visible r m) anchor.contains) at bit
    change linear (difference r anchor w.contains) m.contains=false at eq
    rw [difference_read,bit] at eq
    cases h : linear (visible r m) anchor.contains <;> rw [h] at eq <;> contradiction
  · exact valid.1.filter _

def offer (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations) : Option Mask :=
  (badMask cap r anchor g).bind (observe cap r anchor)

theorem offer_some (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations)
    (valid : TallyProject.Valid cap r) (zero : Period.Learn.Homogeneous g)
    (f : Mask) (found : offer cap r anchor g=some f) :
    (∃ m : Mask,g.Holds m.contains ∧ ¬ (Period.Learn.equation f).Holds m.contains) ∧
    (∀ n,Constant r anchor n→(Period.Learn.equation f).Holds n.contains) ∧
    f⊆TallyProject.names r.1 ∧ f.Nodup := by
  obtain ⟨m,hm,obs⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨fit,_⟩ := bad_some cap r anchor g valid zero m hm
  obtain ⟨excluded,sound,scope,nd⟩ := observe_some cap r anchor m f valid obs
  exact ⟨⟨m,fit,excluded⟩,sound,scope,nd⟩

theorem offer_none (cap : Nat) (r : TallyRow) (anchor : Mask) (g : Equations)
    (valid : TallyProject.Valid cap r) (zero : Period.Learn.Homogeneous g)
    (found : offer cap r anchor g=none) : ∀ m,g.Holds m.contains→Constant r anchor m := by
  cases h : badMask cap r anchor g with
  | none => exact bad_none cap r anchor g valid zero h
  | some m =>
    have yes := (bad_some cap r anchor g valid zero m h).2
    have live := observe_total cap r anchor m yes
    have eq : observe cap r anchor m=none := by simpa [offer,h] using found
    rw [eq] at live
    contradiction

#print axioms difference_read
#print axioms constant_exact
#print axioms generators_suffice
#print axioms test_exact
#print axioms observe_some
#print axioms offer_some
#print axioms offer_none

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull
