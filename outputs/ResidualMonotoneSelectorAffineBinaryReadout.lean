import ResidualMonotoneSelectorAffineCollectivePeel
import ResidualAffinePhaseMaskSeedBinary

/-! Reuse one affine readout and its compilable binary clauses for all
opposite-row denials of a conditioned exterior. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open AffineRows (Equations)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 8500
set_option maxHeartbeats 2900000

abbrev Cache := SeedBinary.Catalog × CNF Nat

def rowCode (d : SeedBinary.Catalog) (r : Clause Nat) : Option (CNF Nat) :=
  SeedBinary.encode (r.map (SeedBinary.read d))

def binaryRows (d : SeedBinary.Catalog) (f : CNF Nat) : CNF Nat :=
  f.flatMap fun r => (rowCode d r).getD []

def demands (r : Clause Nat) : CNF Nat := r.map fun l => [AffineClauseVolume.opposite l]

def board (c : Closed) (other : CNF Nat) : Equations :=
  SeedBinary.extend (c.1,c.2 ++ other)

def build (c : Closed) (other : CNF Nat) : Cache :=
  let system := board c other
  let analysis := SignedAffineStamps.analyze system
  let d := (XORSAT.labels system,analysis.2)
  (d,if analysis.1 then binaryRows d c.2 else [[]])

def binaryRefute (cache : Cache) (s : Clause Nat) : Bool :=
  !TwoSAT.solve (cache.2 ++ binaryRows cache.1 (demands s))

def test (c : Closed) (cache : Cache) (s : Clause Nat) : Bool :=
  binaryRefute cache s || blocked c s

def throughBinary (c : Closed) (other : CNF Nat) (r : Clause Nat) : Bool :=
  let piece := conditioned c r
  let cache := build piece other
  other.all (test piece cache)

def criterion (f : Equations) (p : BoundedPivot.Input) : Bool :=
  factoredBy throughBinary f p || safe f p

def Complete (d : SeedBinary.Catalog) (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∃ out, rowCode d r = some out

theorem demands_exact (r : Clause Nat) (a : Assignment) :
    (demands r).eval a = true ↔ r.eval a = false := by
  rw [← AffineClauseVolume.deny_exact]
  simp only [demands,AffineClauseVolume.deny,CNF.eval_eq_true_iff,List.forall_mem_map,
    AffineSystem.Holds,AffineClauseLearning.pin_exact,Clause.eval_cons,Clause.eval_nil,Bool.or_false]

private theorem row_exact {F : Equations} {seed model : Assignment}
    (reads : SeedBinary.Reads F seed model) {r : Clause Nat}
    (named : ∀ l ∈ r,l.1 ∈ XORSAT.labels F) {out : CNF Nat}
    (got : rowCode (SeedBinary.data F) r = some out) :
    out.eval seed = true ↔ r.eval model = true := by
  rw [SeedBinary.encode_exact got,SeedBinary.denial_exact reads r named]
  cases r.eval model <;> decide

theorem binaryRows_sound {F : Equations} {seed model : Assignment}
    (reads : SeedBinary.Reads F seed model) {f : CNF Nat}
    (named : ∀ r ∈ f,∀ l ∈ r,l.1 ∈ XORSAT.labels F) (holds : f.eval model = true) :
    (binaryRows (SeedBinary.data F) f).eval seed = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro clause used
  obtain ⟨r,hr,emitted⟩ := List.mem_flatMap.mp used
  cases got : rowCode (SeedBinary.data F) r with
  | none => simp [got] at emitted
  | some out =>
    apply (CNF.eval_eq_true_iff ..).mp ((row_exact reads (named r hr) got).mpr
      ((CNF.eval_eq_true_iff ..).mp holds r hr))
    simpa [got] using emitted

theorem binaryRows_exact {F : Equations} {seed model : Assignment}
    (reads : SeedBinary.Reads F seed model) {f : CNF Nat}
    (named : ∀ r ∈ f,∀ l ∈ r,l.1 ∈ XORSAT.labels F) (complete : Complete (SeedBinary.data F) f) :
    (binaryRows (SeedBinary.data F) f).eval seed = true ↔ f.eval model = true := by
  refine ⟨?_,binaryRows_sound reads named⟩
  intro holds
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨out,got⟩ := complete r used
  apply (row_exact reads (named r used) got).mp
  exact (CNF.eval_eq_true_iff ..).mpr (fun clause hr =>
    (CNF.eval_eq_true_iff ..).mp holds clause
      (List.mem_flatMap.mpr ⟨r,used,by simpa [got] using hr⟩))

theorem binaryRows_width (d : SeedBinary.Catalog) (f : CNF Nat) :
    ∀ r ∈ binaryRows d f,r.length ≤ 2 := by
  intro r used
  obtain ⟨raw,_,posted⟩ := List.mem_flatMap.mp used
  cases got : rowCode d raw with
  | none => simp [got] at posted
  | some out => exact SeedBinary.encode_width got r (by simpa [got] using posted)

theorem binaryRows_count (d : SeedBinary.Catalog) (f : CNF Nat) :
    (binaryRows d f).length ≤ 4*f.length := by
  induction f with
  | nil => simp [binaryRows]
  | cons r rs ih =>
    change ((rowCode d r).getD [] ++ binaryRows d rs).length ≤ 4 * (rs.length + 1)
    have cap : ((rowCode d r).getD []).length ≤ 4 := by
      cases got : rowCode d r with
      | none => simp [got]
      | some out => simpa only [got,Option.getD_some] using SeedBinary.encode_count got
    rw [List.length_append]
    omega

private theorem source_named {c : Closed} {other : CNF Nat} {r : Clause Nat} (used : r ∈ c.2)
    {l : Literal Nat} (hit : l ∈ r) : l.1 ∈ XORSAT.labels (board c other) :=
  SeedBinary.ordinary_named (q := (c.1,c.2 ++ other)) (List.mem_append_left _ used) hit

private theorem demand_named {c : Closed} {other : CNF Nat} {s : Clause Nat} (used : s ∈ other)
    {r : Clause Nat} (needs : r ∈ demands s) {l : Literal Nat} (hit : l ∈ r) :
    l.1 ∈ XORSAT.labels (board c other) := by
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp needs
  obtain rfl := List.mem_singleton.mp hit
  exact SeedBinary.ordinary_named (q := (c.1,c.2 ++ other)) (l := original)
    (List.mem_append_right _ used) member

private theorem build_live (c : Closed) (other : CNF Nat)
    (live : (SignedAffineStamps.analyze (board c other)).1 = true) :
    build c other =
      (SeedBinary.data (board c other),binaryRows (SeedBinary.data (board c other)) c.2) := by
  simp only [build,live,ite_true]
  rfl

theorem binaryRefute_sound {c : Closed} {other : CNF Nat} {s : Clause Nat}
    (used : s ∈ other) (hit : binaryRefute (build c other) s = true) :
    ¬ AffineClauseVolume.Satisfiable (restrict c s) := by
  rintro ⟨a,fit⟩
  obtain ⟨denied,affine,ordinary⟩ := (restrict_exact c s a).mp fit
  let F := board c other
  have base : F.Holds a := (SeedBinary.extend_holds ..).mpr affine
  have live := (SignedAffineStamps.analyze_live F).mpr ⟨a,base⟩
  have reads : SeedBinary.Reads F a a := fun _ there => SignedAffineStamps.stamp_value F base there
  have keep := binaryRows_sound reads (fun _ hr _ hl => source_named (c := c) (other := other) hr hl) ordinary
  have pins := binaryRows_sound reads (fun _ hr _ hl => demand_named (c := c) used hr hl) ((demands_exact ..).mpr denied)
  rw [binaryRefute,build_live c other live,Bool.not_eq_true',Bool.eq_false_iff] at hit
  apply hit
  exact (TwoSAT.solve_eq_true_iff _).mpr ⟨fun r hr => (List.mem_append.mp hr).elim
    (binaryRows_width (SeedBinary.data F) c.2 r) (binaryRows_width (SeedBinary.data F) (demands s) r),a,by
      simpa only [CNF.eval_append,Bool.and_eq_true] using And.intro keep pins⟩

theorem binaryRefute_exact_of_complete {c : Closed} {other : CNF Nat} {s : Clause Nat} (used : s ∈ other)
    (whole : Complete (SeedBinary.data (board c other)) c.2)
    (pins : Complete (SeedBinary.data (board c other)) (demands s)) :
    binaryRefute (build c other) s = true ↔ ¬ AffineClauseVolume.Satisfiable (restrict c s) := by
  refine ⟨binaryRefute_sound used,?_⟩
  intro no
  let F := board c other
  by_cases live : (SignedAffineStamps.analyze F).1 = true
  · rw [binaryRefute,build_live c other live,Bool.not_eq_true',Bool.eq_false_iff]
    intro yes
    obtain ⟨seed,fit⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    rw [CNF.eval_append,Bool.and_eq_true] at fit
    have size : ((XORSAT.labels F).map seed).length = (XORSAT.labels F).length := List.length_map _
    obtain ⟨model,base,reads⟩ := SignedAffineStamps.seed_model F live size
    have kept := (binaryRows_exact (seed := seed) reads
      (fun _ hr _ hl => source_named (c := c) (other := other) hr hl) whole).mp fit.1
    have denial := (binaryRows_exact (seed := seed) reads
      (fun _ hr _ hl => demand_named (c := c) used hr hl) pins).mp fit.2
    exact no ⟨model,(restrict_exact c s model).mpr
      ⟨(demands_exact ..).mp denial,(SeedBinary.extend_holds (c.1,c.2 ++ other) model).mp base,kept⟩⟩
  · have code : (build c other).2 = [[]] := by simp [build,F] at live ⊢; simp [live]
    rw [binaryRefute,code,Bool.not_eq_true',Bool.eq_false_iff]
    intro yes
    obtain ⟨a,fit⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    simp [CNF.eval_cons,Clause.eval_nil] at fit

theorem throughBinary_sound : ThroughCheck.Sound throughBinary := by
  intro c other r hit a original denied s used refuted
  let piece := conditioned c r
  have chosen : test piece (build piece other) s = true := List.all_eq_true.mp hit s used
  simp only [test,Bool.or_eq_true] at chosen
  rcases chosen with binary | old
  · exact binaryRefute_sound used binary ⟨a,(pair_exact ..).mpr ⟨refuted,denied,original⟩⟩
  · exact blocked_sound old a original denied refuted

theorem throughBinary_retains {c : Closed} {other : CNF Nat} {r : Clause Nat}
    (hit : through c other r = true) : throughBinary c other r = true := by
  exact List.all_eq_true.mpr (fun s used => Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mp hit s used)))

theorem criterion_sound : Criterion.Sound criterion := by
  intro f p a hit base kept
  simp only [criterion,Bool.or_eq_true] at hit
  exact hit.elim (fun h => factoredBy_sound throughBinary_sound h base kept)
    (fun h => (erase_exact h base).mp kept)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

