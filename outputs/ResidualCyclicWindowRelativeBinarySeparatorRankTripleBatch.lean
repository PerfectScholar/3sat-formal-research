import ResidualCyclicWindowRelativeBinarySeparatorRankJointSaturationNative
import ResidualJointParityTriplePeelNative

/-! Join the extension information of disjoint three-port regions before compilation. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleBatch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin PhaseJoin.Cofactor
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TernaryMixedRelation (Point Table points points_complete pointOf)
open TwoTerminal (Names mem_local outsideRows)
open TwoTerminal.SignedIncidence.Components (discover discover_mem catalogue_ready catalogue_closed)
open BinaryTorsoPath.Mixed (orElse_sound)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold localState rowSupport)

namespace Geometry
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel
  (cut candidates candidates_poly)
end Geometry

namespace Encoding
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile
  (Ports Reports pinned pinned_exact pinned_poly complete complete_poly admitted admitted_poly compile compile_exact compile_shape compile_poly)
end Encoding

set_option maxRecDepth 15000
set_option maxHeartbeats 3400000

abbrev Ports := Encoding.Ports
abbrev Evidence := Table × Table
abbrev Group := Names × Evidence
abbrev Request := State × Ports
abbrev Assembly := List Group × State

def Admits (q : Request) (b : Point) : Prop := ∃ a,Model q.1 a ∧ pointOf q.2 a = b

def cells (rs : Encoding.Reports) (value : Bool) : Table :=
  (rs.filter fun r => r.2 == some value).map Prod.fst

theorem cells_lookup (ask : Point → Option Bool) (b : Point) (value : Bool) :
    (cells (points.map fun x => (x,ask x)) value).contains b = true ↔ ask b = some value := by
  rw [List.contains_iff_mem]
  constructor
  · intro used
    obtain ⟨r,found,rfl⟩ := List.mem_map.mp used
    obtain ⟨seen,result⟩ := List.mem_filter.mp found
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp seen
    exact beq_iff_eq.mp result
  · intro result
    exact List.mem_map.mpr ⟨(b,ask b),
      List.mem_filter.mpr ⟨List.mem_map_of_mem (points_complete b),beq_iff_eq.mpr result⟩,rfl⟩

def observe (cap : Nat) (q : Request) : Encoding.Reports :=
  points.map fun b => (b,AffineRelativeBasis.solveRank cap (Encoding.pinned q.1 q.2 b))

def evidence (cap : Nat) (q : Request) : Evidence :=
  let rs := observe cap q
  (cells rs true,cells rs false)

private theorem answer_exact {cap : Nat} {q : Request} {b : Point} {value : Bool}
    (found : AffineRelativeBasis.solveRank cap (Encoding.pinned q.1 q.2 b) = some value) :
    value = true ↔ Admits q b :=
  (AffineRelativeBasis.solveRank_exact found).trans (Encoding.pinned_exact ..)

def regions (q : Request) : List Names := discover (Geometry.cut q.1 q.2)

def reports (cap : Nat) (q : Request) : List Group :=
  (regions q).map fun ns => (ns,evidence cap (localState q.1 ns,q.2))

def Valid (q : Request) (gs : List Group) : Prop :=
  ∀ g ∈ gs,g.1 ∈ regions q ∧
    (∀ b,g.2.1.contains b = true → Admits (localState q.1 g.1,q.2) b) ∧
    (∀ b,g.2.2.contains b = true → ¬ Admits (localState q.1 g.1,q.2) b)

theorem reports_valid (cap : Nat) (q : Request) : Valid q (reports cap q) := by
  intro g used
  obtain ⟨ns,listed,rfl⟩ := List.mem_map.mp used
  refine ⟨listed,?_,?_⟩
  · intro b yes
    exact (answer_exact ((cells_lookup _ b true).mp yes)).mp rfl
  · intro b no admit
    exact Bool.false_ne_true ((answer_exact ((cells_lookup _ b false).mp no)).mpr admit)

def completeGroup (g : Group) : Bool :=
  points.all fun b => g.2.1.contains b || g.2.2.contains b

def cell (gs : List Group) (b : Point) : Option Bool :=
  if gs.any (fun g => g.2.2.contains b) then some false
  else if gs.all (fun g => g.2.1.contains b) then some true else none

def joined (gs : List Group) : Encoding.Reports := points.map fun b => (b,cell gs b)

theorem cell_exact {q : Request} {gs : List Group} (valid : Valid q gs) {b : Point} {value : Bool}
    (found : cell gs b = some value) :
    value = true ↔ ∀ g ∈ gs,Admits (localState q.1 g.1,q.2) b := by
  by_cases bad : gs.any (fun g => g.2.2.contains b) = true
  · unfold cell at found
    rw [ite_eq_left bad] at found
    have no : value = false := Option.some.inj found.symm
    subst value
    obtain ⟨g,used,absent⟩ := List.any_eq_true.mp bad
    exact ⟨fun h => (Bool.false_ne_true h).elim,
      fun hs => False.elim ((valid g used).2.2 b absent (hs g used))⟩
  · by_cases good : gs.all (fun g => g.2.1.contains b) = true
    · unfold cell at found
      rw [ite_eq_right bad,ite_eq_left good] at found
      have yes : value = true := Option.some.inj found.symm
      exact ⟨fun _ g used => (valid g used).2.1 b (List.all_eq_true.mp good g used),fun _ => yes⟩
    · unfold cell at found
      rw [ite_eq_right bad,ite_eq_right good] at found
      contradiction

def build (p : Ports) (gs : List Group) : Option Assembly :=
  if gs.isEmpty then none
  else
    let r := joined gs
    if Encoding.complete r then (Encoding.compile p (Encoding.admitted r)).map (gs,·) else none

def prepare (cap : Nat) (q : Request) : Option Assembly :=
  let gs := reports cap q
  (build q.2 gs).orElse (fun _ => build q.2 (gs.filter completeGroup))

theorem build_data {p : Ports} {gs : List Group} {out : Assembly} (hit : build p gs = some out) :
    gs ≠ [] ∧ Encoding.complete (joined gs) = true ∧
      ∃ summary,Encoding.compile p (Encoding.admitted (joined gs)) = some summary ∧ out = (gs,summary) := by
  dsimp only [build] at hit
  split at hit
  · contradiction
  · rename_i nonempty
    split at hit
    · rename_i known
      obtain ⟨summary,compiled,same⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨fun eq => nonempty (List.isEmpty_iff.mpr eq),known,summary,compiled,same.symm⟩
    · contradiction

theorem prepare_data {cap : Nat} {q : Request} {out : Assembly} (found : prepare cap q = some out) :
    out.1 ≠ [] ∧ Valid q out.1 ∧ Encoding.complete (joined out.1) = true ∧
      Encoding.compile q.2 (Encoding.admitted (joined out.1)) = some out.2 := by
  let gs := reports cap q
  have assemble {chosen : List Group} (subset : chosen ⊆ gs) (hit : build q.2 chosen = some out) :
      out.1 ≠ [] ∧ Valid q out.1 ∧ Encoding.complete (joined out.1) = true ∧
        Encoding.compile q.2 (Encoding.admitted (joined out.1)) = some out.2 := by
    obtain ⟨nonempty,complete,summary,ready,rfl⟩ := build_data hit
    exact ⟨nonempty,fun g used => reports_valid cap q g (subset used),complete,ready⟩
  change (build q.2 gs).orElse (fun _ => build q.2 (gs.filter completeGroup)) = some out at found
  cases h : build q.2 gs with
  | none =>
    rw [h] at found
    exact assemble List.filter_sublist.subset found
  | some a =>
    have same := Option.some.inj (show some a = some out from by simpa [h] using found)
    subst out
    exact assemble (fun _ used => used) h

def erased (gs : List Group) : Names := (gs.map Prod.fst).flatten

def replace (s : State) (a : Assembly) : State :=
  (restAffine s (erased a.1) ++ a.2.1,a.2.2 ++ outsideRows s.2 (erased a.1))

/-- Exact projection of selected regions through their actual boundary relations. -/
theorem local_projection {q : Request} {gs : List Group}
    (ok : Valid q gs) (a : Nat → Bool) :
    (restAffine q.1 (erased gs)).Holds a ∧
      (∀ g ∈ gs,Admits (localState q.1 g.1,q.2) (pointOf q.2 a)) ∧
      (outsideRows q.1.2 (erased gs)).eval a = true ↔
        ∃ b,Model q.1 b ∧ ∀ v ∉ erased gs,b v = a v := by
  have listed (ns : Names) (used : ns ∈ gs.map Prod.fst) : ns ∈ regions q := by
    obtain ⟨g,here,rfl⟩ := List.mem_map.mp used
    exact (ok g here).1
  have closed (ns : Names) (used : ns ∈ gs.map Prod.fst) {r : Clause Nat}
      (local_ : r ∈ TwoTerminal.localRows (scaffold q.1) ns) {l : Literal Nat} (seen : l ∈ r) :
      l.1 ∈ AffineScopedShortening.labels q.2 ∨ l.1 ∈ ns := by
    by_cases port : l.1 ∈ AffineScopedShortening.labels q.2
    · exact .inl port
    · have live : l.1 ∈ candidates q.1 :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp local_).1,l.2,seen⟩)
      exact .inr (catalogue_closed (discover_mem.mp (listed ns used)) r local_ l seen
        (List.mem_filter.mpr ⟨live,by simpa using port⟩))
  refine projectRegions_by (s := q.1) (groups := gs) (border := fun v => v ∈ AffineScopedShortening.labels q.2)
    (summary := fun x => ∀ g ∈ gs,Admits (localState q.1 g.1,q.2) (pointOf q.2 x)) ?_ ?_ ?_ ?_ ?_ a
  · intro ns hns ms hms v hvm hvn
    exact Blocks.overlap_equal (catalogue_ready (Geometry.cut q.1 q.2))
      (discover_mem.mp (listed ns hns)) (discover_mem.mp (listed ms hms)) hvm hvn
  · intro ns hns v hv port
    have active := Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp (listed ns hns)) hv)
    have off := (List.mem_filter.mp active.2).2
    exact (by simpa using off : v ∉ AffineScopedShortening.labels q.2) port
  · intro ns hns e he v hv
    obtain ⟨source,touch⟩ := List.mem_filter.mp he
    obtain ⟨u,hu,near⟩ := List.any_eq_true.mp touch
    have region : rowSupport e ∈ TwoTerminal.localRows (scaffold q.1) ns :=
      mem_local.mpr ⟨List.mem_append_right _ (List.mem_map_of_mem (f := rowSupport) source),
        (u,true),List.mem_map_of_mem hu,List.contains_iff_mem.mp near⟩
    exact closed ns hns region (List.mem_map_of_mem (f := fun x => (x,true)) hv)
  · intro ns hns r hr l hl
    obtain ⟨source,u,hu,near⟩ := mem_local.mp hr
    exact closed ns hns (mem_local.mpr ⟨List.mem_append_left _ source,u,hu,near⟩) hl
  · intro w
    constructor
    · intro adm ns hns
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hns
      obtain ⟨model,holds,agrees⟩ := adm g hg
      refine ⟨model,holds,?_⟩
      intro v port
      simp only [AffineScopedShortening.labels,List.mem_cons,List.not_mem_nil,or_false] at port
      rcases port with rfl | rfl | rfl
      · exact congrArg Prod.fst agrees
      · exact congrArg (fun b => b.2.1) agrees
      · exact congrArg (fun b => b.2.2) agrees
    · intro adm g hg
      obtain ⟨model,holds,same⟩ := adm g.1 (List.mem_map_of_mem hg)
      exact ⟨model,holds,Prod.ext (same _ (by simp [AffineScopedShortening.labels]))
        (Prod.ext (same _ (by simp [AffineScopedShortening.labels])) (same _ (by simp [AffineScopedShortening.labels])))⟩

theorem joined_projection {q : Request} {gs : List Group}
    (ok : Valid q gs) (full : Encoding.complete (joined gs) = true) (a : Nat → Bool) :
    (restAffine q.1 (erased gs)).Holds a ∧
      (Encoding.admitted (joined gs)).contains (pointOf q.2 a) = true ∧
      (outsideRows q.1.2 (erased gs)).eval a = true ↔
        ∃ b,Model q.1 b ∧ ∀ v ∉ erased gs,b v = a v := by
  let b := pointOf q.2 a
  have used : (b,cell gs b) ∈ joined gs := List.mem_map_of_mem (points_complete b)
  obtain ⟨value,reply⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp full _ used)
  change cell gs b = some value at reply
  rw [← local_projection ok a]
  change _ ∧ (cells (joined gs) true).contains b = true ∧ _ ↔ _
  rw [joined,cells_lookup,reply,Option.some.injEq,cell_exact ok reply]

theorem replace_exact {q : Request} {gs : List Group} {summary : State}
    (ok : Valid q gs) (full : Encoding.complete (joined gs) = true)
    (compiled : Encoding.compile q.2 (Encoding.admitted (joined gs)) = some summary) (a : Nat → Bool) :
    Model (replace q.1 (gs,summary)) a ↔ ∃ b,Model q.1 b ∧ ∀ v ∉ erased gs,b v = a v := by
  rw [← joined_projection ok full]
  have exact' := Encoding.compile_exact compiled a
  simp only [replace,Model,BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleProfile.Model,AffineRelativeBasis.holds_append,CNF.eval_append,Bool.and_eq_true] at exact' ⊢
  tauto

theorem prepare_width {cap : Nat} {q : Request} {out : Assembly} (found : prepare cap q = some out)
    (small : Small q.1.2) : Small (replace q.1 out).2 := by
  have shape := (Encoding.compile_shape (prepare_data found).2.2.2).2.2
  intro r hr
  rcases List.mem_append.mp hr with new | old
  · exact (shape r new).1
  · exact small r (TwoTerminal.mem_outside.mp old).1

theorem prepare_sat {cap : Nat} {q : Request} {out : Assembly} (found : prepare cap q = some out) :
    Satisfiable (replace q.1 out) ↔ Satisfiable q.1 := by
  obtain ⟨_,valid,full,compiled⟩ := prepare_data found
  have exactness := replace_exact valid full compiled
  exact ⟨fun ⟨a,holds⟩ => let ⟨b,yes,_⟩ := (exactness a).mp holds; ⟨b,yes⟩,
    fun ⟨a,holds⟩ => ⟨a,(exactness a).mpr ⟨a,holds,fun _ _ => rfl⟩⟩⟩

def tryPorts (cap : Nat) (q : Request) : Option Bool :=
  (prepare cap q).bind fun batch => JointSaturation.solveFixed cap (replace q.1 batch)

theorem tryPorts_exact {cap : Nat} {q : Request} {b : Bool} (small : Small q.1.2)
    (out : tryPorts cap q = some b) : b = true ↔ Satisfiable q.1 := by
  obtain ⟨batch,plan,decided⟩ := Option.bind_eq_some_iff.mp out
  exact (JointSaturation.solveFixed_exact (prepare_width plan small) decided).trans (prepare_sat plan)

def tryTriples (cap : Nat) (s : State) : Option Bool :=
  (Geometry.candidates (candidates s)).findSome? fun p => tryPorts cap (s,p)

theorem tryTriples_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : tryTriples cap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some out
  exact tryPorts_exact (q := (s,p)) small hit

#print axioms cell_exact
#print axioms replace_exact
#print axioms prepare_sat
#print axioms tryTriples_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleBatch
