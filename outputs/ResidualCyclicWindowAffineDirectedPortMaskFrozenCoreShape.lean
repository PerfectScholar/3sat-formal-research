import ResidualCyclicWindowAffineDirectedPortMaskFrozenCore

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 2800000
set_option maxRecDepth 17500

def negated (r : Clause Nat) : Clause Nat := r.map Std.Sat.Literal.negate

theorem retained_pairs {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) :
    PortSymmetry.Repair.retained (build f).2 pivot = pairs f := by
  have keep : ((pairs f).filter fun r => !r.contains pivot) = pairs f := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨x,_,y,_,rfl⟩ := pair_covers shape hr
    simp [edge,pivot]
  have remove : ((f.distinctVars.map gate).filter fun r => !r.contains pivot) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    simp [gate,edge,pivot]
  change (((pairs f) ++ f.distinctVars.map gate).filter fun r => !r.contains pivot) = pairs f
  rw [List.filter_append,keep,remove,List.append_nil]

theorem positive_pair_table {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3)
    {x y : Nat} (hx : x ∈ f.vars) (hy : y ∈ f.vars) :
    rowTable (GuardImplicationTable.build (source (build f).2 pivot)) (edge x.succ y.succ) =
      ((true,true),(true,false)) := by
  let o := GuardImplicationTable.build (source (build f).2 pivot)
  have bit (w : PortSymmetry.Bits) :
      PortSymmetry.allowed o (x.succ,y.succ) w = (w == (true,true)) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq]
    change PortSymmetry.allowed (GuardImplicationTable.build (source (build f).2 pivot))
        (x.succ,y.succ) w = true ↔ _
    rw [PortSymmetry.allowed_exact (source_width (thin f) pivot)]
    constructor
    · rintro ⟨a,model,eq⟩
      have all := ((source_cube shape a).mp model).2
      rw [← eq]
      simp [PortSymmetry.read,all x hx,all y hy]
    · intro eq
      exact ⟨known,source_known shape,by rw [eq]; simp [PortSymmetry.read,known]⟩
  have table : PortSymmetry.tableAt o (x.succ,y.succ) = ((false,false),(false,true)) := by
    unfold PortSymmetry.tableAt PortSymmetry.tabulate
    rw [bit,bit,bit,bit]
    rfl
  change avoiding (PortSymmetry.tableAt o (x.succ,y.succ)) (false,false) = _
  rw [table]
  rfl

theorem emit_pair {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) {r : Clause Nat}
    (used : r ∈ pairs f) :
    emit (PortSymmetry.scope r,rowTable (GuardImplicationTable.build (source (build f).2 pivot)) r) =
      ([],[negated r]) := by
  obtain ⟨x,hx,y,hy,rfl⟩ := pair_covers shape used
  rw [positive_pair_table shape hx hy]
  rfl

theorem compiled_core {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) :
    compile (build f) pivot =
      (AffineClauseLearning.pin (0,true) :: PortSymmetry.Repair.Homogeneous.directions (build f).1,
        (pairs f).dedup.map negated) := by
  let rs := (pairs f).dedup
  have reports : (catalogue (build f) pivot).map emit =
      rs.map (fun r => ([],[negated r]) : Clause Nat → State) := by
    unfold catalogue
    rw [retained_pairs shape,List.map_map]
    exact List.map_congr_left fun r hr => emit_pair shape (List.mem_dedup.mp hr)
  have noEq : (rs.map (fun r => ([],[negated r]) : Clause Nat → State)).flatMap Prod.fst = [] := by
    rw [List.flatMap_map]
    have empty (xs : CNF Nat) : (xs.flatMap fun _ => ([] : XORSAT.System)) = [] := by
      induction xs with
      | nil => rfl
      | cons r xs ih => simp [List.flatMap_cons,ih]
    exact empty rs
  have body : (rs.map (fun r => ([],[negated r]) : Clause Nat → State)).flatMap Prod.snd = rs.map negated := by
    rw [List.flatMap_map]
    have singletons (xs : CNF Nat) : (xs.flatMap fun r => [negated r]) = xs.map negated := by
      induction xs with
      | nil => rfl
      | cons r tail ih => simp [List.flatMap_cons,ih]
    exact singletons rs
  let kernel := PortSymmetry.Repair.Homogeneous.directions (build f).1
  let data := (catalogue (build f) pivot).map emit
  change (AffineClauseLearning.pin (0,true) :: (kernel ++ data.flatMap Prod.fst),
    data.flatMap Prod.snd) = (AffineClauseLearning.pin (0,true) :: kernel,rs.map negated)
  unfold data
  rw [reports,noEq,body,List.append_nil]

theorem pair_count (f : CNF Nat) : (pairs f).length = 3 * f.length := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [pairs,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,triangle] at ih ⊢
    omega

theorem compiled_size {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) :
    (compile (build f) pivot).1.length = f.length + 1 ∧
      (compile (build f) pivot).2.length ≤ 3 * f.length := by
  rw [compiled_core shape]
  constructor
  · simp [build,PortSymmetry.Repair.Homogeneous.directions]
  · change ((pairs f).dedup.map negated).length ≤ 3 * f.length
    rw [List.length_map,← pair_count f]
    exact (List.dedup_sublist _).length_le

theorem compiled_parts_live {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) :
    XORSAT.Satisfiable (compile (build f) pivot).1 ∧ (compile (build f) pivot).2.Satisfiable := by
  rw [compiled_core shape]
  constructor
  · refine ⟨fun _ => true,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | old
    · rfl
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp old
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
      rfl
  · refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨x,_,y,_,rfl⟩ := pair_covers shape (List.mem_dedup.mp hr)
    rfl

theorem compiled_exact {f : CNF Nat} (shape : ExactPositive f) :
    Satisfiable (compile (build f) pivot) ↔ f.OneSatisfiable :=
  (compile_exact (thin f) pivot).trans (uniform_exact shape)

#print axioms positive_pair_table
#print axioms compiled_core
#print axioms compiled_size
#print axioms compiled_parts_live
#print axioms compiled_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore
