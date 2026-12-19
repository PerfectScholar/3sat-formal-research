import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsOracle
import ResidualScopeGuardWitnessPropagationPrivateSplitJointSixNative

/-! Test small selections of whole supports without branching on the full residual. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups

open Cslib.Logic.PL
open GuardImplicationTable (Oracle build)
open GuardAnchorChain (Fits condition_exact)
open TernaryTable (Sample assignment samples)
open NAE (Hypergraph ThreeUniform LargeUnions Agrees)
open DistinctSupports (support support_mem)

set_option maxHeartbeats 1250000

def signed (p : List Nat × Sample) : Clause Nat := p.1.map fun v => (v,assignment p.2 v)
abbrev Plan := Oracle × (CNF Nat × CNF Nat)
abbrev Ready := Oracle × (CNF Nat × List Nat)

def prepare (p : Plan) : Ready := (p.1,gather p.2,p.2.2.distinctVars)
def accepts (p : Ready × Sample) : Bool :=
  p.1.2.1.eval (assignment p.2) && pinOK (p.1.1,signed (p.1.2.2,p.2))

def tested (k : Nat) (p : Ready) : Bool := (samples (3*k) p.2.2).any fun bits => accepts (p,bits)
def test (k : Nat) (p : Plan) : Bool := tested k (prepare p)

def withOracle (k : Nat) (p : CNF Nat × Oracle) : Bool :=
  (offers k p.1).all fun g => test k (p.2,p.1,g)

def solve (k : Nat) (p : GuardAnchorChain.Trial) : Bool := withOracle k (p.1,build (Six.frame p))
def solvePatch (k : Nat) (p : (CNF Nat × CNF Nat) × Clause Nat) : Bool := solve k (gather p.1,p.2)

theorem signed_exact (ns : List Nat) (bits : Sample) (a : Nat → Bool) :
    Fits (signed (ns,bits)) a ↔ ∀ v ∈ ns, a v = assignment bits v := by
  simp [Fits,signed,Literal.eval_eq_true_iff]

private theorem gather_scope {f g : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (used : r ∈ gather (f,g)) (seen : l ∈ r) : l.1 ∈ g.distinctVars := by
  rw [gather_exact] at used
  obtain ⟨q,hq,same⟩ := mem_patch.mp (rowsOn_mem.mp used).2
  obtain ⟨m,hm,loc⟩ := support_mem.mp (same.symm ▸ support_mem.mpr ⟨l,seen,rfl⟩)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,m.2,by simpa [← loc] using hm⟩)

private theorem gather_agrees {f g : CNF Nat} {a b : Nat → Bool} (same : ∀ v ∈ g.distinctVars, a v = b v)
    (model : (gather (f,g)).eval a = true) : (gather (f,g)).eval b = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨l,hl,sign⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(same l.1 (gather_scope used hl)).symm.trans sign⟩

theorem test_exact {base f g : CNF Nat} {k : Nat} (binary : ∀ r ∈ base, r.length ≤ 2)
    (width : ∀ r ∈ g, r.length ≤ 3) (size : g.length ≤ k) :
    test k (build base,f,g) = true ↔ ∃ a, base.eval a = true ∧ (gather (f,g)).eval a = true := by
  have small : g.distinctVars.length ≤ 3*k := by
    rw [CNF.length_distinctVars]
    exact (List.toFinset_card_le g.vars).trans ((CNF.length_vars_le_mul_length width).trans (Nat.mul_le_mul_left 3 size))
  simp only [test,tested,prepare,List.any_eq_true,accepts,Bool.and_eq_true,pinOK_exact binary,signed_exact]
  constructor
  · rintro ⟨bits,_,good,a,core,same⟩
    exact ⟨a,core,gather_agrees (fun v hv => (same v hv).symm) good⟩
  · rintro ⟨a,core,model⟩
    obtain ⟨bits,used,same⟩ := TernaryTable.samples_complete small (CNF.nodup_distinctVars g) a
    exact ⟨bits,used,gather_agrees (fun v hv => (same v hv).symm) model,a,core,fun v hv => (same v hv).symm⟩

private theorem same_pins {pins : Clause Nat} {a b : Nat → Bool} (ha : Fits pins a) (hb : Fits pins b) :
    Agrees (Short.domain pins) a b := by
  intro v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact ((Literal.eval_eq_true_iff ..).mp (hb l hl)).trans ((Literal.eval_eq_true_iff ..).mp (ha l hl)).symm

private theorem transfer_pins {pins : Clause Nat} {a b : Nat → Bool} (ha : Fits pins a)
    (same : Agrees (Short.domain pins) a b) : Fits pins b := by
  intro l hl
  exact (Literal.eval_eq_true_iff b l).mpr
    ((same l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hl))).trans ((Literal.eval_eq_true_iff a l).mp (ha l hl)))

theorem solve_true_of_model {f : CNF Nat} {pins : Clause Nat} {k : Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {a : Nat → Bool} (fit : Fits pins a) (model : f.eval a = true) : solve k (f,pins) = true := by
  apply List.all_eq_true.mpr
  intro g listed
  obtain ⟨sub,size⟩ := offer_shape listed
  have short := Short.conditioned_width (w := 2) (by decide) (f,pins)
  apply (test_exact short (fun q hq => width q (sub hq)) size).mpr
  have kept : (Short.retain 2 (f,pins)).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  refine ⟨a,(condition_exact _ _ _).mpr ⟨fit,kept⟩,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rw [gather_exact] at hr
  exact (CNF.eval_eq_true_iff ..).mp model r (rowsOn_mem.mp hr).1

theorem solve_exact {f : CNF Nat} {es : Hypergraph} {cap k : Nat} (shape : DistinctThree f) (cover : Covers f es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (limit : (patch f).card ≤ cap)
    (pins : Clause Nat) (scope : (Short.domain pins).card ≤ 2*k+5) :
    solve k (f,pins) = true ↔ ∃ a, Fits pins a ∧ f.eval a = true := by
  have width : ∀ r ∈ f, r.length ≤ 3 := fun r hr => (shape r hr).1.le
  refine ⟨?_,fun ⟨_,fit,model⟩ => solve_true_of_model width fit model⟩
  intro yes
  have short := Short.conditioned_width (w := 2) (by decide) (f,pins)
  have testAll : ∀ g ∈ offers k f, ∃ a, (Six.frame (f,pins)).eval a = true ∧ (gather (f,g)).eval a = true := by
    intro g listed
    obtain ⟨sub,size⟩ := offer_shape listed
    have all : (offers k f).all (fun g => test k (build (Six.frame (f,pins)),f,g)) = true := yes
    exact (test_exact short (fun r hr => width r (sub hr)) size).mp (List.all_eq_true.mp all g listed)
  have empty : [] ∈ offers k f := by cases k <;> simp [offers]
  obtain ⟨a,frameModel,_⟩ := testAll [] empty
  have fixed := ((condition_exact _ _ _).mp frameModel).1
  have tests : Tests k f (Short.domain pins) a := by
    intro t sub size
    obtain ⟨g,listed,tag⟩ := offers_complete sub size
    obtain ⟨b,core,model⟩ := testAll g listed
    obtain ⟨fit,kept⟩ := (condition_exact (Short.retain 2 (f,pins)) pins b).mp core
    rw [Short.retain_exact shape pins 2] at kept
    rw [gather_exact,tag] at model
    exact ⟨b,same_pins fixed fit,kept,model⟩
  obtain ⟨b,agree,model⟩ := (projection_groups cover uniform expands limit (Short.domain pins) a scope).mp tests
  exact ⟨b,transfer_pins fixed agree,model⟩

theorem solvePatch_exact {f g : CNF Nat} {es : Hypergraph} {cap k : Nat} (selected : g ⊆ f)
    (shape : DistinctThree f) (cover : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap)
    (limit : (patch g).card ≤ cap) (pins : Clause Nat) (scope : (Short.domain pins).card ≤ 2*k+5) :
    solvePatch k ((f,g),pins) = true ↔ ∃ a, Fits pins a ∧ (rowsOn f (patch g)).eval a = true := by
  unfold solvePatch
  simp only [gather_exact]
  exact solve_exact (fun r hr => shape r (rowsOn_mem.mp hr).1) (fun r hr => cover r (rowsOn_mem.mp hr).1)
    uniform expands (by rwa [patch_complete selected]) pins scope

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
