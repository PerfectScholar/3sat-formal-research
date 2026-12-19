
import ResidualBinarySaturationSharedRoles
import ResidualBinarySaturationCutMatching
import ResidualScopeGuardStarTriangleFreeSharedRanks

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open AffineEmptyThreeEncoding.Padding (padded padded_shape pigeonhole_shape)
open ChainMatching.Layout (Arranged)
open Encoding (Site sites)
open Encoding.SharedPads (assemble palette Proper compress proper_colour)
open RelationalPorts (projectRow projectRow_sound prepare_assembled_arranged)
open SemanticSupport.ForcedFlood.Detach (learned learned_sound)
open CutScopes (Connected)

set_option maxHeartbeats 1850000

def prepare (k : Nat) (f : CNF Nat) : CNF Nat :=
  f.filterMap (projectRow (context k f))

theorem prepare_entails (k : Nat) {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (prepare k f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro q use
  obtain ⟨r,hr,project⟩ := List.mem_filterMap.mp use
  exact projectRow_sound project model (learned_sound (k := k) model)
    ((CNF.eval_eq_true_iff ..).mp model r hr)

theorem prepare_arranged {g : Padding.Gadget} {paint : Site → Nat} {f raw : CNF Nat}
    (name : Nat ↪ Nat) (conn : Connected g) (separate : Separated f paint) (width : f.IsExactThreeDistinct)
    (view : Arranged raw ((Encoding.SharedPads.encode g paint f).relabel name)) :
    Arranged (prepare g.formula.numVars raw) (f.relabel (name ∘ original)) :=
  prepare_assembled_arranged name width view (discover_roles name.injective conn separate (presents view)
    (fun _ hs => List.mem_dedup.mpr (List.mem_map_of_mem hs)))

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
  if rejectsThrough k f then some false else CutScopes.run k f

theorem rejects_sound {k : Nat} {f : CNF Nat} (hit : rejects k f = true) : ¬ f.Satisfiable := by
  have preserve : (reduced k f).Satisfiable ↔ (prepare k f).Satisfiable := by
    unfold reduced
    exact (exists_congr (fun a => by rw [ChainMatching.Layout.layout_exact])).trans
      ((exists_congr (fun a => ChainMatching.Layout.clean_exact _ a)).trans
        ((CompanionCollapse.collapse_sat _).trans (CompanionSquare.contract_sat _)))
  rintro ⟨a,model⟩
  exact ChainMatching.reject_sound hit (preserve.mpr ⟨a,prepare_entails k model⟩)

theorem run_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : run k f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases yes : rejectsThrough k f = true
  · have eq : some false = some b := by simpa [run,yes] using hit
    obtain rfl := (Option.some.inj eq).symm
    obtain ⟨_,_,bad⟩ := (rejectsThrough_exact k f).mp yes
    simp [rejects_sound bad]
  · exact CutScopes.run_exact (by simpa [run,yes] using hit)

theorem run_retains {k : Nat} {f : CNF Nat} {b : Bool} (hit : CutScopes.run k f = some b) :
    run k f = some b := by
  by_cases yes : rejectsThrough k f = true
  · obtain ⟨_,_,bad⟩ := (rejectsThrough_exact k f).mp yes
    have verdict : b = false := Bool.eq_false_iff.mpr (fun h => rejects_sound bad ((CutScopes.run_exact hit).mp h))
    simp [run,yes,verdict]
  · simp [run,yes,hit]

theorem run_shared_pigeonhole {g : Padding.Gadget} {paint : Site → Nat} {k m n : Nat}
    (conn : Connected g) (cap : g.formula.numVars ≤ k) (positive : 0 < n) (crowded : n < m)
    (separate : Separated (padded (pigeonhole m n)) paint) (name : Nat ↪ Nat) {raw : CNF Nat}
    (view : Arranged raw ((Encoding.SharedPads.encode g paint (padded (pigeonhole m n))).relabel name)) :
    run k raw = some false := by
  let source : Nat ↪ Nat := ⟨name ∘ original,fun _ _ eq => by
    have code := name.injective eq
    unfold original at code
    omega⟩
  have recovered : Arranged (prepare g.formula.numVars raw) ((padded (pigeonhole m n)).relabel source) :=
    prepare_arranged name conn separate (padded_shape (pigeonhole_shape m n)) view
  have rejects' : rejects g.formula.numVars raw = true :=
    CompanionSquare.PigeonholeMatching.padded_crowded_rejects source positive crowded recovered
  have yes := (rejectsThrough_exact k raw).mpr ⟨_,cap,rejects'⟩
  simp [run,yes]

theorem run_compressed_pigeonhole {g : Padding.Gadget} {k m n : Nat}
    (conn : Connected g) (cap : g.formula.numVars ≤ k) (positive : 0 < n) (crowded : n < m)
    (name : Nat ↪ Nat) {raw : CNF Nat}
    (view : Arranged raw ((compress g (padded (pigeonhole m n))).relabel name)) :
    run k raw = some false :=
  run_shared_pigeonhole conn cap positive crowded (separated_of_proper (proper_colour _)) name view

/-- Keeping only the slot as the colour shares each of the three attachments
    across the entire source. This deliberately drops the stronger properness
    requirement used for the triangle-free shape theorem. -/
theorem three_port_pigeonhole {g : Padding.Gadget} {k m n : Nat}
    (conn : Connected g) (cap : g.formula.numVars ≤ k) (positive : 0 < n) (crowded : n < m)
    (name : Nat ↪ Nat) {raw : CNF Nat}
    (view : Arranged raw ((Encoding.SharedPads.encode g Prod.snd (padded (pigeonhole m n))).relabel name)) :
    (palette Prod.snd (padded (pigeonhole m n))).length ≤ 3 ∧ run k raw = some false := by
  refine ⟨?_,run_shared_pigeonhole conn cap positive crowded (fun _ _ => by change (0 : Nat) ≠ 1; decide) name view⟩
  have sub : palette Prod.snd (padded (pigeonhole m n)) ⊆ List.range 3 := by
    intro c hc
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hc)
    exact List.mem_range.mpr (Encoding.site_mem.mp hs).2
  exact ((List.nodup_dedup _).length_le_of_subset sub).trans (by simp)

#print axioms prepare_entails
#print axioms prepare_arranged
#print axioms run_exact
#print axioms run_retains
#print axioms run_compressed_pigeonhole
#print axioms three_port_pigeonhole

end CanonicalResidual.LocalBinary.SharedAssembly
