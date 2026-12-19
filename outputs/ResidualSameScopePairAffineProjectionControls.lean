import ResidualSameScopePairAffineProjectionSolve
import ResidualSameScopePairBoundaryControls

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Equations)

set_option maxRecDepth 13000
set_option maxHeartbeats 7500000

def fixtureFrame : Frame := (0,(1,2),(3,4))

def fixtureBlock : Block :=
  let parts := tables PairBoundary.wideFormula
  (fixtureFrame,(parts[0]!,parts[1]!))

def fixtureSummary : Summary :=
  ([⟨[],false⟩,⟨[],false⟩],[⟨[1,2],false⟩,⟨[3,4],false⟩,⟨[1,3],true⟩])

def fixtureContext (cross : Bool) : Equations :=
  [⟨[1,2],false⟩,⟨[3,4],false⟩,⟨[1,3],cross⟩]

theorem wide_nae_compiles_to_one_denial : extract fixtureBlock = some fixtureSummary := by
  decide +kernel

theorem opposite_affine_contexts_yield_opposite_answers :
    fromCNF ((fixtureFrame,PairBoundary.wideFormula),fixtureContext false) = some true ∧
      fromCNF ((fixtureFrame,PairBoundary.wideFormula),fixtureContext true) = some false ∧
      fromCNF ((fixtureFrame,PairBoundary.wideFormula),[⟨[0],false⟩]) = none := by
  decide +kernel

private def sample (x a b : Nat) (test : Bool → Bool → Bool → Bool) : Table :=
  let ns := [x,a,b]
  (ns,words.filter fun w => test (value ns w x) (value ns w a) (value ns w b))

private theorem sample_exact (x a b : Nat) (test : Bool → Bool → Bool → Bool) (model : Nat → Bool) :
    Fits (sample x a b test) model ↔ test (model x) (model a) (model b) = true := by
  have pass (w : List Bool) (agree : Agrees (sample x a b test) w model) :
      test (value [x,a,b] w x) (value [x,a,b] w a) (value [x,a,b] w b) =
        test (model x) (model a) (model b) := by
    have hx : value [x,a,b] w x = model x := agree x (by simp [sample])
    have ha : value [x,a,b] w a = model a := agree a (by simp [sample])
    have hb : value [x,a,b] w b = model b := agree b (by simp [sample])
    rw [hx,ha,hb]
  constructor
  · rintro ⟨w,used,agree⟩
    exact (pass w agree).symm.trans (List.mem_filter.mp used).2
  · intro hit
    obtain ⟨w,listed,agree⟩ := words_complete [x,a,b] (by simp) model
    exact ⟨w,List.mem_filter.mpr ⟨listed,(pass w agree).trans hit⟩,agree⟩

def asymmetric : Block :=
  (fixtureFrame,(sample 0 1 2 fun h a b => !h || a || b,
    sample 0 3 4 fun h c d => h || (c && d)))

def asymmetricOK (a : Nat → Bool) : Bool := (a 1 || a 2) || (a 3 && a 4)

theorem asymmetric_projection_exact (a : Nat → Bool) :
    (∃ v : Bool,Fits asymmetric.2.1 (patch 0 a v) ∧ Fits asymmetric.2.2 (patch 0 a v)) ↔
      asymmetricOK a = true := by
  have test : ∀ a b c d : Bool,
      (∃ h : Bool, (!h || a || b) = true ∧ (h || (c && d)) = true) ↔
      ((a || b) || (c && d)) = true := by decide
  simpa [asymmetric,fixtureFrame,sample_exact,patch,asymmetricOK] using test (a 1) (a 2) (a 3) (a 4)

theorem asymmetric_tables_are_declined : extract asymmetric = none := by decide +kernel

private def tripleXor (a b c : Nat → Bool) : Nat → Bool := fun i => (a i ^^ b i) ^^ c i

private theorem affine_closed {f : Equations} {a b c : Nat → Bool}
    (ha : f.Holds a) (hb : f.Holds b) (hc : f.Holds c) : f.Holds (tripleXor a b c) := by
  intro e he
  have al := ha e he
  have bl := hb e he
  have cl := hc e he
  change (e.vars.map a).sum = e.rhs at al
  change (e.vars.map b).sum = e.rhs at bl
  change (e.vars.map c).sum = e.rhs at cl
  change (e.vars.map fun i => (a i + b i) + c i).sum = e.rhs
  rw [List.sum_map_add,List.sum_map_add,al,bl,cl]
  cases e.rhs <;> rfl

private def overridePorts (p q : Bool) (a : Nat → Bool) : Nat → Bool :=
  fun i => if i = 1 then p else if i = 2 then q else a i

private theorem positive_forces_all_zero_ports {s : Summary}
    (spec : ∀ a : Nat → Bool,Models s a ↔ asymmetricOK a = true)
    (a : Nat → Bool) (one : a 1 = false) (two : a 2 = false) : s.1.Holds a := by
  let l := overridePorts true false a
  let r := overridePorts false true a
  let both := overridePorts true true a
  have left := ((spec l).mpr (by simp [l,overridePorts,asymmetricOK])).1
  have right := ((spec r).mpr (by simp [r,overridePorts,asymmetricOK])).1
  have jointly := ((spec both).mpr (by simp [both,overridePorts,asymmetricOK])).1
  have combined : tripleXor l r both = a := by
    funext i
    by_cases e₁ : i = 1
    · subst i
      simp [tripleXor,l,r,both,overridePorts,one]
    · by_cases e₂ : i = 2
      · subst i
        simp [tripleXor,l,r,both,overridePorts,two]
      · simp [tripleXor,l,r,both,overridePorts,e₁,e₂]
  rw [← combined]
  exact affine_closed left right jointly

private def zero : Nat → Bool := fun _ => false
private def atThree : Nat → Bool := fun i => i == 3
private def atFour : Nat → Bool := fun i => i == 4

theorem asymmetric_projection_needs_more_than_one_denial :
    ¬ ∃ s : Summary,∀ a : Nat → Bool,Models s a ↔ asymmetricOK a = true := by
  rintro ⟨s,spec⟩
  have must (a : Nat → Bool) (one : a 1 = false) (two : a 2 = false) (bad : asymmetricOK a = false) :
      s.2.Holds a := by
    by_contra no
    exact Bool.false_ne_true (bad.symm.trans ((spec a).mp ⟨positive_forces_all_zero_ports spec a one two,no⟩))
  have forbidden := affine_closed (must zero rfl rfl rfl)
    (must atThree rfl rfl rfl) (must atFour rfl rfl rfl)
  have allowed : asymmetricOK (tripleXor zero atThree atFour) = true := by decide +kernel
  exact ((spec _).mpr allowed).2 forbidden

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection

