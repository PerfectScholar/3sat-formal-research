import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentProjection

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent.Replay

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domains)
open PairCompatibility (Board Endpoint vertices endpoints prepare)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (viable_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared (pairwise_extend)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1650000
set_option maxRecDepth 4550

def negative (r : Clause Nat) : Bool :=
  match r with | [(_,false),(_,false)] => true | _ => false

private theorem negative_spec {r : Clause Nat} (h : negative r = true) :
    ∃ x y : Nat, r = [(x,false),(y,false)] := by
  rcases r with _ | ⟨⟨x,a⟩,_ | ⟨⟨y,b⟩,_ | ⟨l,tail⟩⟩⟩
  · contradiction
  · cases a <;> contradiction
  · cases a <;> cases b <;> first | exact ⟨x,y,rfl⟩ | contradiction
  · cases a <;> cases b <;> contradiction

def assignment (pins : Clause Nat) (v : Nat) : Bool := pins.contains (v,true)

theorem negative_check {f : CNF Nat} (shape : ∀ r ∈ f,negative r = true)
    {pins : Clause Nat} (positive : ∀ l ∈ pins,l.2 = true) :
    checkPins (build f) pins = f.eval (assignment pins) := by
  have binary : ∀ r ∈ f,r.length ≤ 2 := by
    intro r hr
    obtain ⟨x,y,rfl⟩ := negative_spec (shape r hr)
    simp
  rw [pairwise_extend binary]
  apply Bool.eq_iff_iff.mpr
  rw [viable_exact binary]
  constructor
  · rintro ⟨a,model,fits⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨x,y,rfl⟩ := negative_spec (shape r hr)
    have sat := (CNF.eval_eq_true_iff ..).mp model _ hr
    by_cases hx : (x,true) ∈ pins
    · have ax : a x = true := fits (x,true) hx
      have hy : (y,true) ∉ pins := by
        intro yes
        have ay : a y = true := fits (y,true) yes
        simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,ax,ay] at sat
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(y,false),by simp,by simp [assignment,hy]⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(x,false),by simp,by simp [assignment,hx]⟩
  · intro model
    refine ⟨assignment pins,model,fun l hl => ?_⟩
    obtain ⟨v,b⟩ := l
    have tag : b = true := positive (v,b) hl
    subst b
    exact List.contains_iff_mem.mpr hl

def compact (f : CNF Nat) (ds : Domains) : Board :=
  let vs := vertices ds
  let es := endpoints vs
  (vs,es.flatMap fun p =>
    (es.filter fun q => f.eval (assignment (p.2 ++ q.2))).map (p,·))

theorem prepare_compact {f : CNF Nat} {ds : Domains} (shape : ∀ r ∈ f,negative r = true)
    (positive : ∀ d ∈ ds,∀ p ∈ d,∀ l ∈ p,l.2 = true) :
    prepare (build f) ds = compact f ds := by
  have pinSigns (p : Endpoint) (hp : p ∈ endpoints (vertices ds)) : ∀ l ∈ p.2,l.2 = true := by
    obtain ⟨v,hv,seen⟩ := List.mem_flatMap.mp hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
    obtain ⟨⟨domain,i⟩,hd,rfl⟩ := List.mem_map.mp hv
    exact positive domain (List.fst_mem_of_mem_zipIdx hd) r hr
  apply congrArg (fun es => (vertices ds,es))
  apply List.flatMap_congr
  intro p hp
  congr 1
  apply List.filter_congr
  intro q hq
  exact negative_check shape (fun l hl => (List.mem_append.mp hl).elim (pinSigns p hp l) (pinSigns q hq l))

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceCoherent.Replay
