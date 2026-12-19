
import ResidualBinarySaturationCutRoles
import ResidualBinarySaturationConnectedPad
import ResidualBinarySaturationTriangleFreePigeonhole
import ResidualCompanionSquarePigeonholeMatching

namespace CanonicalResidual.LocalBinary.CutScopes

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open AffineEmptyThreeEncoding.Padding (padded padded_shape pigeonhole_shape)
open ChainMatching.Layout (Arranged)
open ResolveWidth (triangleFreePigeonhole triangleFreePigeonhole_unresolved)
open RelationalPorts (projectRow projectRow_sound prepare_with_arranged)
open SemanticSupport.ForcedFlood.Detach (learned learned_sound)

set_option maxHeartbeats 1800000

def prepare (k : Nat) (f : CNF Nat) : CNF Nat :=
  f.filterMap (projectRow (f,marks k f,learned k f))

theorem prepare_entails (k : Nat) {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (prepare k f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q used
  obtain ⟨r,hr,project⟩ := List.mem_filterMap.mp used
  exact projectRow_sound project model (learned_sound (k := k) model)
    ((CNF.eval_eq_true_iff ..).mp model r hr)

theorem prepare_arranged {g : Padding.Gadget} {f raw : CNF Nat} (name : Nat ↪ Nat)
    (conn : Connected g) (width : f.IsExactThreeDistinct)
    (view : Arranged raw ((Encoding.encode g f).relabel name)) :
    Arranged (prepare g.formula.numVars raw) (f.relabel (name ∘ original)) := by
  let shown : Encoding.DetachImage.Presented g f raw name :=
    ⟨fun _ used => ChainMatching.Layout.row_forward view used,fun _ used => by
      obtain ⟨r,hr,perm⟩ := ChainMatching.Layout.row_back view used
      exact ⟨r,hr,perm.symm⟩⟩
  exact prepare_with_arranged name width le_rfl view (discover_roles name.injective conn shown)

def reduced (k : Nat) (f : CNF Nat) : CNF Nat :=
  ChainMatching.Layout.layout (ChainMatching.Layout.clean
    (CompanionCollapse.collapse (CompanionSquare.contract (prepare k f))))

def rejects (k : Nat) (f : CNF Nat) : Bool := ChainMatching.reject (reduced k f)

def rejectsThrough : Nat → CNF Nat → Bool
  | 0, f => rejects 0 f
  | k + 1, f => rejects (k + 1) f || rejectsThrough k f

theorem rejectsThrough_exact (k : Nat) (f : CNF Nat) :
    rejectsThrough k f = true ↔ ∃ i ≤ k, rejects i f = true := by
  induction k with
  | zero => simp [rejectsThrough]
  | succ k ih =>
    rw [rejectsThrough,Bool.or_eq_true,ih]
    constructor
    · rintro (hit | ⟨i,hi,hit⟩)
      · exact ⟨k+1,le_rfl,hit⟩
      · exact ⟨i,hi.trans (Nat.le_succ _),hit⟩
    · rintro ⟨i,bound,hit⟩
      by_cases endPt : i = k+1
      · exact .inl (endPt ▸ hit)
      · exact .inr ⟨i,by omega,hit⟩

def run (k : Nat) (f : CNF Nat) : Option Bool :=
  if rejectsThrough k f then some false else ThreePin.run f

theorem rejects_sound {k : Nat} {f : CNF Nat} (hit : rejects k f = true) : ¬ f.Satisfiable := by
  have preserve :
      (reduced k f).Satisfiable ↔ (prepare k f).Satisfiable := by
    unfold reduced
    exact (exists_congr (fun a => by rw [ChainMatching.Layout.layout_exact])).trans
      ((exists_congr (fun a => ChainMatching.Layout.clean_exact _ a)).trans
        ((CompanionCollapse.collapse_sat _).trans (CompanionSquare.contract_sat _)))
  rintro ⟨a,model⟩
  exact ChainMatching.reject_sound hit (preserve.mpr ⟨a,prepare_entails k model⟩)

theorem run_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : run k f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases found : rejectsThrough k f = true
  · have eq : some false = some b := by simpa [run,found] using hit
    obtain rfl := (Option.some.inj eq).symm
    obtain ⟨_,_,bad⟩ := (rejectsThrough_exact k f).mp found
    simp [rejects_sound bad]
  · exact ThreePin.run_exact (by simpa [run,found] using hit)

theorem run_retains {k : Nat} {f : CNF Nat} {b : Bool} (hit : ThreePin.run f = some b) :
    run k f = some b := by
  by_cases found : rejectsThrough k f = true
  · obtain ⟨_,_,bad⟩ := (rejectsThrough_exact k f).mp found
    have verdict : b = false := Bool.eq_false_iff.mpr (fun yes =>
      rejects_sound bad ((ThreePin.run_exact hit).mp yes))
    simp [run,found,verdict]
  · simp [run,found,hit]

theorem rejects_image {g : Padding.Gadget} {m n : Nat}
    (conn : Connected g) (positive : 0 < n) (crowded : n < m) (name : Nat ↪ Nat) {f : CNF Nat}
    (view : Arranged f ((triangleFreePigeonhole g m n).relabel name)) :
    rejects g.formula.numVars f = true := by
  let source : Nat ↪ Nat := ⟨name ∘ original,fun _ _ eq => by
    have code := name.injective eq
    unfold original at code
    omega⟩
  have recovered : Arranged (prepare g.formula.numVars f) ((padded (pigeonhole m n)).relabel source) :=
    prepare_arranged name conn (padded_shape (pigeonhole_shape m n)) view
  exact CompanionSquare.PigeonholeMatching.padded_crowded_rejects source positive crowded recovered

theorem run_image {g : Padding.Gadget} {k m n : Nat}
    (conn : Connected g) (cap : g.formula.numVars ≤ k) (positive : 0 < n) (crowded : n < m)
    (name : Nat ↪ Nat) {f : CNF Nat} (view : Arranged f ((triangleFreePigeonhole g m n).relabel name)) :
    run k f = some false := by
  have yes := (rejectsThrough_exact k f).mpr
    ⟨g.formula.numVars,cap,rejects_image conn positive crowded name view⟩
  simp [run,yes]

theorem strict_gain {g : Padding.Gadget} (conn : Connected g) {m n : Nat}
    (crowded : n < m) (wide : 5 < n) :
    ThreePin.run (triangleFreePigeonhole g m n) = none ∧
      run g.formula.numVars (triangleFreePigeonhole g m n) = some false := by
  refine ⟨triangleFreePigeonhole_unresolved g crowded wide,?_⟩
  let raw := triangleFreePigeonhole g m n
  have relabelId : raw.relabel (id : Nat → Nat) = raw := by
    induction raw with
    | nil => rfl
    | cons r rs ih =>
      change r.relabel id :: CNF.relabel id rs = r :: rs
      rw [ih]
      have same : r.relabel id = r := by simp [Clause.relabel,Prod.map_id]
      rw [same]
  have view : Arranged raw (raw.relabel (Function.Embedding.refl Nat)) := by
    change Arranged raw (raw.relabel id)
    rw [relabelId]
    exact ⟨raw,.refl _,List.forall₂_refl _⟩
  exact run_image conn le_rfl (by omega) crowded (Function.Embedding.refl Nat) view

theorem unmarked_family_exists :
    ∃ g : Padding.Gadget, Connected g ∧ ∀ m n : Nat, n < m → 5 < n →
      ThreePin.run (triangleFreePigeonhole g m n) = none ∧
        run g.formula.numVars (triangleFreePigeonhole g m n) = some false := by
  obtain ⟨g,conn⟩ := connected_gadget_exists
  exact ⟨g,conn,fun _ _ => strict_gain conn⟩

#print axioms prepare_entails
#print axioms prepare_arranged
#print axioms run_exact
#print axioms run_retains
#print axioms run_image
#print axioms unmarked_family_exists

end CanonicalResidual.LocalBinary.CutScopes
