import ResidualCyclicWindowAffineProjectedCutNative
import ResidualAffineObservationRankPrivateGroupReadingsNative

/-! Replace the product of cut words by a binary CNF joining named parity
readouts. The affine definitions of the readouts lie on their respective sides. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineRows (Eqn)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)
open TwoTerminal (Names)
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors (outsideNames)

namespace Readings
export CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings
  (old bank assemble assemble_board assemble_pointwise assemble_poly read_board readOld extend binding fresh)
end Readings

namespace Regional
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (attempt attempt_exact attempt_poly compile compile_spec)
end Regional

set_option maxHeartbeats 3200000
set_option maxRecDepth 17000

def forbidden (g : Names) (e : Eqn) (b : Bool) : Rows :=
  [⟨mask e g,b⟩,⟨TwoBitContraction.rim g e,!(e.rhs + b)⟩]

def exclusions (g : Names) (es : Rows) : List Rows :=
  es.flatMap fun e => [forbidden g e false,forbidden g e true]

def lifted (s : State) (g : Names) : State :=
  Readings.assemble (CutStream.cutBoard s.1 g) (exclusions g (CutStream.cutRows s.1 g))

def compile (s : State) (g : Names) : State :=
  let cut := lifted s g
  (cut.1,s.2.relabel Readings.old ++ cut.2)

private theorem original_in_base (es : Rows) (g : Names) {a : Nat → Bool}
    (valid : es.Holds a) : (CutStream.cutBoard es g).Holds a :=
  (holds_append ..).mpr ⟨(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩,
    (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,valid⟩⟩

private theorem one_exact (g : Names) (e : Eqn) (a : Nat → Bool) :
    (¬ (forbidden g e false).Holds a) ∧ (¬ (forbidden g e true).Holds a) ↔ e.Holds a := by
  have self : CutStream.splice g a a = a := by funext v; simp [CutStream.splice]
  have split := ThreeBitBranch.splice_parity g e.vars a a
  rw [self] at split
  change parity e.vars a = parity (mask e g) a + parity (TwoBitContraction.rim g e) a at split
  have pair (b : Bool) : (forbidden g e b).Holds a ↔
      parity (mask e g) a = b ∧ parity (TwoBitContraction.rim g e) a = !(e.rhs+b) := by
    simp [forbidden,AffineSystem.Holds,AffineEquation.Holds,parity]
  change _ ↔ parity e.vars a = e.rhs
  rw [split,pair false,pair true]

  generalize parity (mask e g) a = x
  generalize parity (TwoBitContraction.rim g e) a = y
  generalize e.rhs = r
  cases x <;> cases y <;> cases r <;> decide

theorem exclusions_exact (g : Names) (es : Rows) (a : Nat → Bool) :
    (∀ o ∈ exclusions g es,¬ o.Holds a) ↔ es.Holds a := by
  constructor
  · intro good e used
    apply (one_exact g e a).mp
    exact ⟨good _ (List.mem_flatMap.mpr ⟨e,used,by simp⟩),
      good _ (List.mem_flatMap.mpr ⟨e,used,by simp⟩)⟩
  · intro base o used
    obtain ⟨e,he,which⟩ := List.mem_flatMap.mp used
    have allowed := (one_exact g e a).mpr (base e he)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl | rfl
    · exact allowed.1
    · exact allowed.2

theorem cut_models (s : State) (g : Names) (a : Nat → Bool) :
    (compile s g).1.Holds a ∧ (compile s g).2.eval a = true ↔
      (lifted s g).1.Holds a ∧
        s.1.Holds (Readings.readOld a) ∧ s.2.eval (Readings.readOld a) = true := by
  have rename : (s.2.relabel Readings.old).eval a = s.2.eval (Readings.readOld a) :=
    by rw [CNF.eval_relabel]; rfl
  change (lifted s g).1.Holds a ∧ ((s.2.relabel Readings.old) ++ (lifted s g).2).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true,rename]
  apply and_congr_right
  intro board
  have base := Readings.read_board board
  have cut := (Readings.assemble_pointwise board).trans
    ((exclusions_exact ..).trans (AffineRelativeBasis.select_exact (CutStream.cutBoard s.1 g) s.1 _ base))
  exact ⟨fun h => ⟨cut.mp h.2,h.1⟩,fun h => ⟨h.2,cut.mpr h.1⟩⟩

theorem compile_exact (s : State) (g : Names) : Satisfiable (compile s g) ↔ Satisfiable s := by
  constructor
  · rintro ⟨b,board,body⟩
    exact ⟨Readings.readOld b,((cut_models s g b).mp ⟨board,body⟩).2⟩
  · rintro ⟨a,base,body⟩
    let bank := Readings.bank (exclusions g (CutStream.cutRows s.1 g))
    let b := Readings.extend bank a
    have old : Readings.readOld b = a := by
      funext v
      have even : (2*v) % 2 = 0 := by omega
      have index : (2*v)/2 = v := by omega
      change Readings.extend bank a (2*v) = a v
      simp [Readings.extend,even,index]
    have on : (lifted s g).1.Holds b := Readings.assemble_board (original_in_base s.1 g base)
    exact ⟨b,(cut_models s g b).mpr ⟨on,by rwa [old],by rwa [old]⟩⟩

private theorem exclusion_width {g : Names} {es o : Rows} (used : o ∈ exclusions g es) : o.length = 2 := by
  obtain ⟨e,_,which⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  rcases which with rfl | rfl <;> rfl

theorem links_width (s : State) (g : Names) (c : Clause Nat) (used : c ∈ (lifted s g).2) :
    c.length = 2 := by
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp used
  change (o.map _).length = 2
  rw [List.length_map,exclusion_width ho]

theorem links_count (s : State) (g : Names) :
    (lifted s g).2.length = 2 * (CutStream.cutRows s.1 g).length := by
  have count (es : Rows) : (exclusions g es).length = 2 * es.length := by
    induction es with
    | nil => rfl
    | cons e tail ih =>
      rw [show exclusions g (e :: tail) = [forbidden g e false,forbidden g e true] ++ exclusions g tail from rfl,
        List.length_append,ih]
      simp only [List.length_cons,List.length_nil]
      omega
  change (List.map _ (exclusions g (CutStream.cutRows s.1 g))).length = _
  rw [List.length_map,count]

theorem compile_width {s : State} (width : ∀ c ∈ s.2,c.length ≤ 2) (g : Names) :
    ∀ c ∈ (compile s g).2,c.length ≤ 2 := by
  intro c used
  rcases List.mem_append.mp used with old | link
  · obtain ⟨r,full,rfl⟩ := List.mem_map.mp old
    simpa [Clause.relabel] using width r full
  · exact Nat.le_of_eq (links_width s g c link)


private theorem support_source {g : Names} {es : Rows} {vs : Names}
    (used : vs ∈ Readings.bank (exclusions g es)) :
    ∃ e ∈ es, vs = mask e g ∨ vs = TwoBitContraction.rim g e := by
  obtain ⟨pick,inRows,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨o,inList,inPair⟩ := List.mem_flatten.mp inRows
  obtain ⟨e,inCut,which⟩ := List.mem_flatMap.mp inList
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  refine ⟨e,inCut,?_⟩
  rcases which with rfl | rfl <;>
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false] at inPair <;>
    rcases inPair with rfl | rfl <;> simp

theorem support_count (g : Names) (es : Rows) :
    (Readings.bank (exclusions g es)).length ≤ 2 * es.length := by
  let names := es.flatMap fun e => [mask e g,TwoBitContraction.rim g e]
  have cover : Readings.bank (exclusions g es) ⊆ names := by
    intro k hk
    obtain ⟨e,used,side⟩ := support_source hk
    exact List.mem_flatMap.mpr ⟨e,used,by rcases side with rfl | rfl <;> simp⟩
  have unique : (Readings.bank (exclusions g es)).Nodup := List.nodup_dedup _
  have size (xs : Rows) : (xs.flatMap fun e => [mask e g,TwoBitContraction.rim g e]).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x tail ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [List.length_cons,List.length_nil]
      omega
  exact (unique.length_le_of_subset cover).trans_eq (size es)

def IsLocal (g : Names) (e : Eqn) : Prop :=
  (∀ v ∈ e.vars,v % 2 = 0 → v/2 ∈ g) ∨ (∀ v ∈ e.vars,v % 2 = 0 → v/2 ∉ g)

private theorem move_local {g : Names} {e : Eqn} (locality : LocalRebase.OnSide g e) :
    IsLocal g (CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.move e) := by
  have lift (v : Nat) (used : v ∈ e.vars.map Readings.old) :
      ∃ u ∈ e.vars,v/2 = u := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp used
    change ∃ w ∈ e.vars,(2*u)/2 = w
    exact ⟨u,hu,by omega⟩
  rcases locality with inside | outside
  · left
    intro v hv _
    obtain ⟨u,hu,read⟩ := lift v hv
    exact read.symm ▸ inside hu
  · right
    intro v hv _
    obtain ⟨u,hu,read⟩ := lift v hv
    exact read.symm ▸ outside u hu

private theorem binding_local {g : Names} {es : Rows} {vs : Names}
    (used : vs ∈ Readings.bank (exclusions g es)) :
    IsLocal g (Readings.binding (Readings.bank (exclusions g es)) vs) := by
  have lift (v : Nat) (seen : v ∈ (Readings.binding (Readings.bank (exclusions g es)) vs).vars)
      (even : v % 2 = 0) : ∃ u ∈ vs,v/2 = u := by
    rcases List.mem_cons.mp seen with eq | rest
    · rw [eq] at even
      change (2 * (Readings.bank (exclusions g es)).idxOf vs + 1) % 2 = 0 at even
      omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp rest
      change ∃ w ∈ vs,(2*u)/2 = w
      exact ⟨u,hu,by omega⟩
  obtain ⟨e,_,side⟩ := support_source used
  rcases side with rfl | rfl
  · left
    intro v hv even
    obtain ⟨u,hu,eq⟩ := lift v hv even
    exact eq.symm ▸ (List.contains_iff_mem.mp (List.mem_filter.mp hu).2)
  · right
    intro v hv even
    obtain ⟨u,hu,eq⟩ := lift v hv even
    have off := (List.mem_filter.mp hu).2
    exact eq.symm ▸ (by simpa using off : u ∉ g)

theorem rows_stay_on_side {s : State} {g : Names} {e : Eqn} (used : e ∈ (compile s g).1) : IsLocal g e := by
  rcases List.mem_append.mp used with old | reading
  · obtain ⟨r,listed,rfl⟩ := List.mem_map.mp old
    apply move_local
    rcases List.mem_append.mp listed with l | out
    · exact .inl (Marginal.projectTo_scope l)
    · right
      intro v hv
      have across := (List.mem_filter.mp (Marginal.projectTo_scope out hv)).2
      simpa using across
  · obtain ⟨vs,inBank,rfl⟩ := List.mem_map.mp reading
    exact binding_local inBank

theorem links_use_only_readouts {s : State} {g : Names} {c : Clause Nat} (used : c ∈ (lifted s g).2)
    {l : Literal Nat} (present : l ∈ c) : l.1 % 2 = 1 := by
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp present
  change (2 * (Readings.bank (exclusions g (CutStream.cutRows s.1 g))).idxOf e.vars + 1) % 2 = 1
  omega


#print axioms support_count
#print axioms rows_stay_on_side
#print axioms links_use_only_readouts
#print axioms exclusions_exact
#print axioms cut_models
#print axioms compile_exact
#print axioms links_width
#print axioms links_count
#print axioms compile_width

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks
