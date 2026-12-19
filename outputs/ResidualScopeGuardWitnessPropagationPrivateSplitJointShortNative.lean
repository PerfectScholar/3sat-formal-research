import ResidualScopeGuardWitnessPropagationPrivateSplitJointShort
import ResidualScopeGuardAnchorChainNative

/-! A single fixed-width residual decides a supplied four- or five-name phase. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Short

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Agrees)
open DistinctSupports (support support_mem)
open GuardAnchorChain (Fits condition condition_exact condition_poly)

set_option maxHeartbeats 1100000

def domain (pins : Clause Nat) : Finset Nat := (pins.map Prod.fst).toFinset
def freeRow (pins r : Clause Nat) : Clause Nat := r.filter fun l => !(pins.map Prod.fst).contains l.1

def retain (w : Nat) (p : GuardAnchorChain.Trial) : CNF Nat := p.1.filter fun r => decide ((freeRow p.2 r).length ≤ w)

def solve (w : Nat) (p : GuardAnchorChain.Trial) : Bool := TwoSAT.solve (condition (retain w p,p.2))

def solvePatch (w : Nat) (p : (CNF Nat × CNF Nat) × Clause Nat) : Bool := solve w (gather p.1,p.2)

private theorem support_free (pins r : Clause Nat) : support (freeRow pins r) = support r \ domain pins := by
  ext v
  simp only [support_mem,freeRow,List.mem_filter,Finset.mem_sdiff,domain,List.mem_toFinset]
  constructor
  · rintro ⟨l,⟨used,off⟩,rfl⟩
    exact ⟨⟨l,used,rfl⟩,by simpa using off⟩
  · rintro ⟨⟨l,used,rfl⟩,off⟩
    exact ⟨l,⟨used,by simp [off]⟩,rfl⟩

private theorem free_length (pins r : Clause Nat) (distinct : (r.map Prod.fst).Nodup) :
    (freeRow pins r).length = (support r \ domain pins).card := by
  have nd : ((freeRow pins r).map Prod.fst).Nodup :=
    ((List.filter_sublist ..).map Prod.fst).nodup distinct
  rw [← support_free]
  simp only [support,List.toFinset_card_of_nodup nd,List.length_map]

theorem retain_exact {f : CNF Nat} (shape : DistinctThree f) (pins : Clause Nat) (w : Nat) :
    retain w (f,pins) = shortSource f (domain pins) w := by
  apply List.filter_congr
  intro r used
  simp only [free_length pins r (shape r used).2]

theorem conditioned_width {w : Nat} (positive : 1 ≤ w) (p : GuardAnchorChain.Trial) :
    ∀ r ∈ condition (retain w p,p.2), r.length ≤ w := by
  intro r used
  rcases List.mem_append.mp used with unit | row
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp unit
    exact positive
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp row
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hq).1).2

private theorem fit_trans {pins : Clause Nat} {a b : Nat → Bool}
    (fit : Fits pins a) (same : Agrees (domain pins) a b) : Fits pins b := by
  intro l used
  apply (Literal.eval_eq_true_iff ..).mpr
  exact (same l.1 (List.mem_toFinset.mpr (List.mem_map_of_mem used))).trans ((Literal.eval_eq_true_iff ..).mp (fit l used))

theorem solve_true_of_model {w : Nat} (positive : 1 ≤ w) (binary : w ≤ 2) {p : GuardAnchorChain.Trial}
    {a : Nat → Bool} (fits : Fits p.2 a) (yes : p.1.eval a = true) : solve w p = true := by
  have retained : (retain w p).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp used).1
  exact (TwoSAT.solve_eq_true_iff _).mpr ⟨fun r hr => (conditioned_width positive p r hr).trans binary,
    a,(condition_exact (retain w p) p.2 a).mpr ⟨fits,retained⟩⟩

theorem solve_exact {f : CNF Nat} {es : Hypergraph} {cap w : Nat} (shape : DistinctThree f) (cover : Covers f es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (limit : (patch f).card ≤ cap)
    (positive : 1 ≤ w) (binary : w ≤ 2) (pins : Clause Nat) (names : (domain pins).card ≤ w+3) :
    solve w (f,pins) = true ↔ ∃ a, Fits pins a ∧ f.eval a = true := by
  refine ⟨?_,fun ⟨_,fits,yes⟩ => solve_true_of_model positive binary fits yes⟩
  intro yes
  obtain ⟨_,a,model⟩ := (TwoSAT.solve_eq_true_iff _).mp yes
  obtain ⟨fits,short⟩ := (condition_exact (retain w (f,pins)) pins a).mp model
  rw [retain_exact shape pins w] at short
  obtain ⟨b,same,holds⟩ := (projection_short cover uniform expands limit (domain pins) a names).mp ⟨a,fun _ _ => rfl,short⟩
  exact ⟨b,fit_trans fits same,holds⟩

theorem solvePatch_exact {f g : CNF Nat} {es : Hypergraph} {cap w : Nat} (selected : g ⊆ f)
    (shape : DistinctThree f) (cover : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap)
    (limit : (patch g).card ≤ cap) (positive : 1 ≤ w) (binary : w ≤ 2)
    (pins : Clause Nat) (names : (domain pins).card ≤ w+3) :
    solvePatch w ((f,g),pins) = true ↔ ∃ a, Fits pins a ∧ (rowsOn f (patch g)).eval a = true := by
  unfold solvePatch
  simp only [gather_exact]
  exact solve_exact (fun r hr => shape r (rowsOn_mem.mp hr).1) (fun r hr => cover r (rowsOn_mem.mp hr).1)
    uniform expands (by rwa [patch_complete selected]) positive binary pins names

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev T := encPair C R
private abbrev Q := encPair (encPair C C) R

private theorem freeRow_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => freeRow p.1 p.2) (encPair R R) R := by
  let A := encPair R R
  have name := map (fst encNat encBool)
  have keep := bool_not.comp (contains (name.comp (fst A L).fst') (snd A L).fst')
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat) (l : Literal Nat) => !(p.1.map Prod.fst).contains l.1)
    (snd R R) keep

theorem retain_poly (w : Nat) : ComputableInPolyTime (retain w) T C := by
  have free := freeRow_poly.comp ((fst T R).snd'.prod (snd T R))
  exact filterWithInput (test := fun (p : GuardAnchorChain.Trial) r => decide ((freeRow p.2 r).length ≤ w))
    (fst C R) (unary_le' ((length_list L).comp free) (const w))

theorem solve_poly (w : Nat) : ComputableInPolyTime (solve w) T encBool :=
  TwoSAT.computableInPolyTime_solve.comp (condition_poly.comp ((retain_poly w).prod (snd C R)))

theorem solvePatch_poly (w : Nat) : ComputableInPolyTime (solvePatch w) Q encBool :=
  (solve_poly w).comp ((gather_poly.comp (fst (encPair C C) R)).prod (snd (encPair C C) R))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Short
