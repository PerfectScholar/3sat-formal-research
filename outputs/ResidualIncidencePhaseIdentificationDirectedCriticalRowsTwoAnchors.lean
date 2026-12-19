import ResidualIncidencePhaseIdentificationDirectedCriticalRowsNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000

abbrev Index := Nat × (Nat × Nat)
abbrev Word := (Bool × Bool) × (Bool × Bool)
abbrev Masks := Word × Word
abbrev Move := Index × Word

def cells : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def readBit (t : Word) (a b : Bool) : Bool :=
  if a then (if b then t.2.2 else t.2.1) else (if b then t.1.2 else t.1.1)

def tabulate (p : Bool → Bool → Bool) : Word :=
  ((p false false,p false true),(p true false,p true true))

theorem read_tabulate (p : Bool → Bool → Bool) (a b : Bool) :
    readBit (tabulate p) a b = p a b := by cases a <;> cases b <;> rfl

def words : List Word := cells.flatMap fun p => cells.map (p,·)

theorem all_words (w : Word) : w ∈ words := by
  rcases w with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

def needs (known : List Report) (s : Index) (sign a b : Bool) : Bool :=
  known.any fun r =>
    (r.1 == (s.1,sign)) && ProjectedPins.Shared.check r.2 [(s.2.1,a),(s.2.2,b)]

def masks (known : List Report) (s : Index) : Masks :=
  (tabulate (needs known s false),tabulate (needs known s true))

def fits (m : Masks) (w : Word) : Bool :=
  cells.all fun p =>
    !(readBit m.1 p.1 p.2 && readBit w p.1 p.2) &&
    !(readBit m.2 p.1 p.2 && !readBit w p.1 p.2)

def chooseValue (d : Move) (a : Nat → Bool) : Bool := readBit d.2 (a d.1.2.1) (a d.1.2.2)

def restore (d : Move) (a : Nat → Bool) : Nat → Bool := Function.update a d.1.1 (chooseValue d a)

def Safe (f : Rows) (d : Move) : Prop := ∀ a,f.eval a = true → f.eval (restore d a) = true

theorem fits_exact (known : List Report) (s : Index) (w : Word) :
    fits (masks known s) w = true ↔
      ∀ sign a b,needs known s sign a b = true → readBit w a b = sign := by
  constructor
  · intro hit sign a b demand
    have used : (a,b) ∈ cells := by cases a <;> cases b <;> decide +kernel
    have both := List.all_eq_true.mp hit (a,b) used
    simp only [masks,read_tabulate,Bool.and_eq_true_iff,Bool.not_eq_true'] at both
    cases sign
    · simpa [demand] using both.1
    · simpa [demand] using both.2
  · intro allowed
    apply List.all_eq_true.mpr
    intro p _
    obtain ⟨a,b⟩ := p
    simp only [masks,read_tabulate,Bool.and_eq_true_iff,Bool.not_eq_true']
    constructor
    · by_cases h : needs known s false a b = true
      · simp [h,allowed false a b h]
      · simp [Bool.eq_false_of_not_eq_true h]
    · by_cases h : needs known s true a b = true
      · simp [h,allowed true a b h]
      · simp [Bool.eq_false_of_not_eq_true h]

theorem needs_exact (f : Rows) (s : Index) (sign a b : Bool) :
    needs (reports f) s sign a b = true ↔
      ∃ j ∈ jobs f,j.1 = (s.1,sign) ∧
        ∃ u : Nat → Bool,(packet f j.2).eval u = true ∧ u s.2.1 = a ∧ u s.2.2 = b := by
  simp only [needs,List.any_eq_true,reports,List.mem_map]
  constructor
  · rintro ⟨_,⟨j,used,rfl⟩,test⟩
    obtain ⟨name,checks⟩ := Bool.and_eq_true_iff.mp test
    rw [cached_exact used] at checks
    obtain ⟨u,model,fit⟩ := (pins_exact (packet_width f j.2) _).mp checks
    exact ⟨j,used,beq_iff_eq.mp name,u,model,
      fit (s.2.1,a) (by simp),fit (s.2.2,b) (by simp)⟩
  · rintro ⟨j,used,name,u,model,fa,fb⟩
    refine ⟨_,⟨j,used,rfl⟩,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr name,?_⟩⟩
    rw [cached_exact used]
    apply (pins_exact (packet_width f j.2) _).mpr
    exact ⟨u,model,by simpa using And.intro fa fb⟩

theorem fits_safe {f : Rows} {s : Index} {w : Word} (hit : fits (masks (reports f) s) w = true) :
    Safe f (s,w) := by
  apply (update_exact f s.1 (chooseValue (s,w))).mpr
  intro j used target u model off
  have named : j.1 = (s.1,j.1.2) := Prod.ext target rfl
  exact (fits_exact (reports f) s w).mp hit j.1.2 (u s.2.1) (u s.2.2)
    ((needs_exact f s ..).mpr ⟨j,used,named,u,packet_forward model off,rfl,rfl⟩)

theorem fits_exact_on_packets {f : Rows} {s : Index} {w : Word}
    (exact_ : ∀ j ∈ jobs f,j.1.1 = s.1 → ExactRows.check f (packet f j.2) = true) :
    fits (masks (reports f) s) w = true ↔ Safe f (s,w) := by
  refine ⟨fits_safe,?_⟩
  intro safe
  apply (fits_exact (reports f) s w).mpr
  intro sign a b forced
  obtain ⟨j,used,eq,u,model,ha,hb⟩ := (needs_exact f s sign a b).mp forced
  have name : j.1.1 = s.1 := congrArg Prod.fst eq
  have ⟨full,off⟩ := (packet_exact_of_entails (exact_ j used name) u).mp model
  have value := (update_exact f s.1 (chooseValue (s,w))).mp safe j used name u full off
  simpa only [chooseValue,ha,hb,congrArg Prod.snd eq] using value

#print axioms all_words
#print axioms needs_exact
#print axioms fits_exact
#print axioms fits_safe
#print axioms fits_exact_on_packets

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors
