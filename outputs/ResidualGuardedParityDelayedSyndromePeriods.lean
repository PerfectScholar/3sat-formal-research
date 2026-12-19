import ResidualGuardedParityDelayedSyndromePeriodsCore
import Mathlib.Data.Nat.Pairing

/-! Encode the common signature directions by affine witnesses, then project every auxiliary name. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods

open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL Cslib.Complexity

def original (v : Nat) : Nat := 2*v

def signal (i j : Nat) : Nat := 4*Nat.pair i j + 1

def movement (i k v : Nat) : Nat := 4*Nat.pair i (Nat.pair k v) + 3

private def readBase (w : Assignment) : Assignment := fun v => w (original v)
private def readSignals (w : Assignment) : Signatures := fun i j => w (signal i j)
private def readShifts (w : Assignment) : Shifts := fun i k v => w (movement i k v)

private def pack (a : Assignment) (s : Signatures) (d : Shifts) : Assignment := fun v =>
  if v%2 = 0 then a (v/2)
  else
    let (i,tail) := Nat.unpair (v/4)
    if v%4 = 1 then s i tail
    else
      let (k,name) := Nat.unpair tail
      d i k name

private theorem pack_base (a : Assignment) (s : Signatures) (d : Shifts) :
    readBase (pack a s d) = a := by
  funext v
  have even : original v % 2 = 0 := by unfold original; omega
  have index : original v / 2 = v := by unfold original; omega
  simp only [readBase,pack,ite_eq_left even,index]

private theorem pack_signals (a : Assignment) (s : Signatures) (d : Shifts) :
    readSignals (pack a s d) = s := by
  funext i j
  have odd : signal i j % 2 ≠ 0 := by unfold signal; omega
  have tag : signal i j % 4 = 1 := by unfold signal; omega
  have pos : signal i j / 4 = Nat.pair i j := by unfold signal; omega
  simp only [readSignals,pack,ite_eq_right odd,pos,Nat.unpair_pair,ite_eq_left tag]

private theorem pack_shifts (a : Assignment) (s : Signatures) (d : Shifts) :
    readShifts (pack a s d) = d := by
  funext i k v
  have odd : movement i k v % 2 ≠ 0 := by unfold movement; omega
  have tag : movement i k v % 4 ≠ 1 := by unfold movement; omega
  have pos : movement i k v / 4 = Nat.pair i (Nat.pair k v) := by unfold movement; omega
  simp only [readShifts,pack,ite_eq_right odd,pos,Nat.unpair_pair,ite_eq_right tag]

private def mainRow (fs : Body) (q : Eqn × Nat) : Eqn :=
  ⟨q.1.vars.map original ++ fs.zipIdx.map (fun p => signal p.2 q.2),q.1.rhs⟩

private def kernelRow (i k : Nat) (e : Eqn) : Eqn := ⟨e.vars.map (movement i k),false⟩

private def matchRow (f : Factor) (i k : Nat) (q : Eqn × Nat) : Eqn :=
  ⟨(restrict f.1 q.1).map (movement i k) ++ [signal i q.2],false⟩

private def optionRows (G : Equations) (factor : Factor × Nat) (option : Equations × Nat) : Equations :=
  (option.1.map (kernelRow factor.2 option.2)) ++
    (G.zipIdx.map (matchRow factor.1 factor.2 option.2))

def expanded (G : Equations) (fs : Body) : Equations :=
  (G.zipIdx.map (mainRow fs)) ++
    (fs.zipIdx.flatMap (fun p => p.1.2.zipIdx.flatMap (optionRows G p)))

private theorem main_exact (fs : Body) (q : Eqn × Nat) (w : Assignment) :
    (mainRow fs q).Holds w ↔
      linear q.1.vars (readBase w) + shiftSum fs 0 q.2 (readSignals w) = q.1.rhs := by
  simp only [mainRow,AffineEquation.Holds,List.map_append,List.sum_append,List.map_map,linear,shiftSum]
  rfl

private theorem kernel_exact (i k : Nat) (e : Eqn) (w : Assignment) :
    (kernelRow i k e).Holds w ↔ linear e.vars (readShifts w i k) = 0 := by
  simp only [kernelRow,AffineEquation.Holds,List.map_map,linear,Bool.zero_eq_false]
  rfl

private theorem match_exact (f : Factor) (i k : Nat) (q : Eqn × Nat) (w : Assignment) :
    (matchRow f i k q).Holds w ↔ value f.1 q.1 (readShifts w i k) = readSignals w i q.2 := by
  have decode (x y : Bool) : x+y = false ↔ x = y := by cases x <;> cases y <;> decide
  simp only [matchRow,AffineEquation.Holds,List.map_append,List.sum_append,List.map_map,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,add_zero,value,readSignals,decode]
  rfl

theorem expanded_exact (G : Equations) (fs : Body) (w : Assignment) :
    (expanded G fs).Holds w ↔ shiftedGuard G fs (readBase w) (readSignals w) ∧
      allShifts G fs 0 (readSignals w) (readShifts w) := by
  simp only [expanded,AffineSystem.Holds,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
    optionRows,shiftedGuard,allShifts,localShift,homogeneous,main_exact,kernel_exact,match_exact]

def hidden (H : Equations) : List Nat :=
  (XORSAT.labels H).filter (fun v => decide (v%2 ≠ 0))

private def bare (a : Assignment) : Assignment := fun v =>
  if v%2 = 0 then a (v/2) else false

def saturate (G : Equations) (fs : Body) : Equations :=
  let H := expanded G fs
  (AffineRows.project H (hidden H)).map (fun e => ⟨e.vars.map (·/2),e.rhs⟩)

private theorem project_even (H : Equations) (e : Eqn) (he : e ∈ AffineRows.project H (hidden H))
    (v : Nat) (hv : v ∈ e.vars) : v%2 = 0 := by
  by_contra odd
  have past := (AffineRows.project_board H (hidden H) e he).subset hv
  have disappears : v ∈ hidden H := List.mem_filter.mpr ⟨past,decide_eq_true odd⟩
  exact AffineRows.project_omits H (hidden H) disappears e he hv

private theorem untagged_exact (G : Equations) (fs : Body) (a : Assignment) :
    (saturate G fs).Holds a ↔ (AffineRows.project (expanded G fs) (hidden (expanded G fs))).Holds (bare a) := by
  simp only [saturate,AffineSystem.Holds,List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  unfold AffineEquation.Holds
  rw [List.map_map]
  have property (v : Nat) (hv : v ∈ e.vars) : (a ∘ (·/2)) v = bare a v := by
    simp only [Function.comp_apply,bare,ite_eq_left (project_even _ e he v hv)]
  rw [List.map_congr_left property]

private theorem extend_holds (G : Equations) (fs : Body) (a : Assignment) (s : Signatures) (d : Shifts)
    (consistent : shiftedGuard G fs a s ∧ allShifts G fs 0 s d) :
    ∃ w, AgreesOutside (hidden (expanded G fs)) w (bare a) ∧ (expanded G fs).Holds w := by
  let H := expanded G fs
  let code := pack a s d
  have packed : H.Holds code := by
    apply (expanded_exact G fs code).mpr
    simpa only [code,pack_base,pack_signals,pack_shifts] using consistent
  let w : Assignment := fun v => if v ∈ hidden H then code v else bare a v
  refine ⟨w,fun v out => ite_eq_right out,?_⟩
  intro e he
  have inside (v : Nat) (hv : v ∈ e.vars) : w v = code v := by
    by_cases even : v%2 = 0
    · have stays : v ∉ hidden H := by simp [hidden,even]
      simp only [w,ite_eq_right stays,code,pack,bare,ite_eq_left even]
    · have moved : v ∈ hidden H :=
        List.mem_filter.mpr ⟨XORSAT.mem_labels.mpr ⟨e,he,hv⟩,decide_eq_true even⟩
      simp only [w,ite_eq_left moved]
  unfold AffineEquation.Holds
  rw [List.map_congr_left inside]
  exact packed e he

theorem saturate_models (G : Equations) (fs : Body) (a : Assignment) :
    (saturate G fs).Holds a ↔
      ∃ s d, shiftedGuard G fs a s ∧ allShifts G fs 0 s d := by
  rw [untagged_exact,AffineRows.project_exact]
  constructor
  · rintro ⟨w,agree,model⟩
    have base : readBase w = a := by
      funext v
      have even : original v % 2 = 0 := by unfold original; omega
      have index : original v / 2 = v := by unfold original; omega
      have stays : original v ∉ hidden (expanded G fs) := by simp [hidden,even]
      simpa only [readBase,bare,ite_eq_left even,index] using agree (original v) stays
    refine ⟨readSignals w,readShifts w,?_⟩
    simpa only [base] using (expanded_exact G fs w).mp model
  · rintro ⟨s,d,main,all⟩
    exact extend_holds G fs a s d ⟨main,all⟩

theorem saturate_exact (G : Equations) (fs : Body) (valid : Valid fs) :
    (∃ a, Holds fs a ∧ (saturate G fs).Holds a) ↔ ∃ a, Holds fs a ∧ G.Holds a := by
  constructor
  · rintro ⟨a,body,model⟩
    obtain ⟨s,d,main,all⟩ := (saturate_models G fs a).mp model
    exact (saturation_exact G fs valid).mp ⟨a,s,d,body,main,all⟩
  · intro model
    obtain ⟨a,s,d,body,main,all⟩ := (saturation_exact G fs valid).mpr model
    exact ⟨a,body,(saturate_models G fs a).mpr ⟨s,d,main,all⟩⟩

theorem saturate_relaxes (G : Equations) (fs : Body) (a : Assignment) (old : G.Holds a) :
    (saturate G fs).Holds a :=
  (saturate_models G fs a).mpr ⟨_,_,admitZero G fs a old⟩

theorem saturate_length (G : Equations) (fs : Body) :
    (saturate G fs).length ≤ (expanded G fs).length := by
  simp only [saturate,List.length_map]
  exact AffineRows.project_length ..

theorem expanded_length (G : Equations) (fs : Body) :
    (expanded G fs).length = G.length + ((fs.map (fun f =>
      (f.2.map (fun F => F.length+G.length)).sum)).sum) := by
  have dropIdx {α : Type} (xs : List α) (cost : α → Nat) :
      (xs.zipIdx.map (fun p => cost p.1)) = xs.map cost := by
    change (xs.zipIdx.map (cost ∘ Prod.fst)) = _
    rw [← List.map_map,List.zipIdx_map_fst]
  simp only [expanded,List.length_append,List.length_map,List.length_zipIdx,List.length_flatMap,optionRows]
  let cost (f : Factor) := (f.2.map (fun F => F.length+G.length)).sum
  have profile : (fs.zipIdx.map (fun p =>
      (p.1.2.zipIdx.map (fun o => o.1.length+G.length)).sum)) = fs.map cost := by
    trans fs.zipIdx.map (fun p => cost p.1)
    · apply List.map_congr_left
      intro p _
      exact congrArg List.sum (dropIdx p.1.2 (fun F : Equations => F.length+G.length))
    · exact dropIdx fs cost
  rw [profile]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.saturate_models
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.saturate_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.expanded_length
