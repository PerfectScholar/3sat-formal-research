import ResidualThreeAnchorCubeConnectivity
import ResidualSemanticSupportTwoPortNeutralNative

namespace CanonicalResidual.ThreeAnchorCube

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset
open PortedLinearPadding (address home)
open PortedLinearPadding.OnePort (Linked)
open TwoTerminal (Closed mem_local)
open SemanticSupport

set_option maxHeartbeats 2100000
set_option maxRecDepth 18500

private def privateSlots : Finset Nat := (Finset.range 27) \ ports

def vertices (n : Nat) : Finset Nat :=
  ports ∪ ((Finset.range n ×ˢ privateSlots).image (fun p => place p.1 p.2))

private theorem private_mem {v : Nat} : v ∈ privateSlots ↔ v < 27 ∧ v ∉ ports := by
  simp [privateSlots]

theorem mem_vertices {n : Nat} (positive : 0 < n) (v : Nat) :
    v ∈ vertices n ↔ v ∈ (table n).vars := by
  constructor
  · intro used
    rcases Finset.mem_union.mp used with tag | off
    · exact live_port positive tag
    · obtain ⟨⟨i,k⟩,both,rfl⟩ := Finset.mem_image.mp off
      obtain ⟨hi,hk⟩ := Finset.mem_product.mp both
      exact live (Finset.mem_range.mp hi) (private_mem.mp hk).1
  · intro used
    obtain ⟨i,hi,k,hk,rfl⟩ := var_origin used
    by_cases tag : k ∈ ports
    · have shown : place i k ∈ ports := by rwa [place_fixed i tag]
      exact Finset.mem_union_left _ shown
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i,k),Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,private_mem.mpr ⟨hk,tag⟩⟩,rfl⟩)

theorem vertex_count (n : Nat) : (vertices n).card = 3 + 24*n := by
  let pairs := Finset.range n ×ˢ privateSlots
  let locate := fun p : Nat × Nat => place p.1 p.2
  have subInj : Set.InjOn locate (↑pairs : Set (Nat × Nat)) := by
    rintro ⟨i,k⟩ hi ⟨j,l⟩ hj same
    obtain ⟨hk,offK⟩ := private_mem.mp (Finset.mem_product.mp hi).2
    obtain ⟨hl,offL⟩ := private_mem.mp (Finset.mem_product.mp hj).2
    change place i k = place j l at same
    have eq : k = l := by
      have res := congrArg (fun v : Nat => v % 32) same
      change place i k % 32 = place j l % 32 at res
      rwa [place_mod i hk,place_mod j hl] at res
    subst l
    simp only [place,offK,ite_false] at same
    exact Prod.ext (by omega) rfl
  have disj : Disjoint ports (pairs.image locate) := by
    rw [Finset.disjoint_left]
    intro v tag used
    obtain ⟨⟨i,k⟩,h,rfl⟩ := Finset.mem_image.mp used
    obtain ⟨hk,off⟩ := private_mem.mp (Finset.mem_product.mp h).2
    change place i k ∈ ports at tag
    have upper := port_range tag
    simp only [place,off,ite_false] at upper
    omega
  change (ports ∪ pairs.image locate).card = _
  rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn subInj]
  change ports.card + (Finset.range n ×ˢ privateSlots).card = _
  rw [Finset.card_product,Finset.card_range,show ports.card = 3 by decide +kernel,
    show privateSlots.card = 24 by decide +kernel,Nat.mul_comm n 24]

def image (n : Nat) (f : CNF Nat) : CNF Nat := PortedLinearPadding.pad (stride n) (table n) f

theorem image_projects {n : Nat} (positive : 0 < n) (f : CNF Nat) (a : Nat → Bool) :
    (∃ w : Nat → Bool, w ∘ home (stride n) = a ∧ (image n f).eval w = true) ↔ f.eval a = true := by
  let witness (b : Bool) := model (fun _ => b)
  have atRoot (b : Bool) : witness b 0 = b := model_fixed _ (by decide)
  exact PortedLinearPadding.pointwise (shape_template positive) witness atRoot
    (fun b => all_ports_extend n (fun _ => b)) f a

theorem image_sat {n : Nat} (positive : 0 < n) (f : CNF Nat) :
    (image n f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,yes⟩
    exact ⟨w ∘ home (stride n),(image_projects positive f _).mp ⟨w,rfl,yes⟩⟩
  · rintro ⟨a,yes⟩
    obtain ⟨w,_,model⟩ := (image_projects positive f a).mpr yes
    exact ⟨w,model⟩

theorem image_poly (n : Nat) : ComputableInPolyTime (image n) encCNF encCNF :=
  PortedLinearPadding.pad_poly (stride n) (table n)

private theorem hole_for {n : Nat} (positive : 0 < n) (root banned : Nat) :
    ∃ d,∀ v ∈ (table n).vars, v = d ↔ address (stride n) root v = banned := by
  by_cases present : ∃ d ∈ (table n).vars,address (stride n) root d = banned
  · obtain ⟨d,_,eq⟩ := present
    exact ⟨d,fun _ _ => ⟨fun same => same.symm ▸ eq,fun same => Nat.add_left_cancel (same.trans eq.symm)⟩⟩
  · refine ⟨stride n,fun v hv => ⟨fun e => (((shape_template positive).range v hv).ne e).elim,?_⟩⟩
    intro eq
    exact (present ⟨v,hv,eq⟩).elim

private theorem erase_cost (s : Finset Nat) (v : Nat) : s.card ≤ (s.erase v).card + 1 := by
  by_cases hit : v ∈ s
  · rw [Finset.card_erase_add_one hit]
  · rw [Finset.erase_eq_of_notMem hit]
    omega

theorem two_port_budget {n : Nat} (positive : 0 < n) {f : CNF Nat} {border : TwoTerminal.Ends}
    {inside : TwoTerminal.Names} {seed : Nat} (liveSeed : seed ∈ (image n f).vars)
    (inSeed : seed ∈ inside) (left : border.1 ∉ inside) (right : border.2 ∉ inside)
    (closed : Closed (image n f) border inside) : 24*n+1 ≤ inside.toFinset.card := by
  obtain ⟨root,homeLive,start,startLive,rfl⟩ := PortedLinearPadding.var_origin (shape_template positive) liveSeed
  obtain ⟨p,offP⟩ := hole_for positive root border.1
  obtain ⟨q,offQ⟩ := hole_for positive root border.2
  let name := address (stride n) root
  have avoidS : start ≠ p ∧ start ≠ q := by
    exact ⟨fun eq => left ((offP _ startLive).mp eq ▸ inSeed),fun eq => right ((offQ _ startLive).mp eq ▸ inSeed)⟩
  have spread (u v : Nat) (_ : u ≠ p ∧ u ≠ q) (vOff : v ≠ p ∧ v ≠ q)
      (edge : Linked (table n) u v) (here : name u ∈ inside) : name v ∈ inside := by
    obtain ⟨r,hr,b,c,hu,hv⟩ := edge
    have old : r.relabel name ∈ image n f := PortedLinearPadding.block_mem homeLive hr
    have src : (name u,b) ∈ r.relabel name := List.mem_map_of_mem hu
    have dst : (name v,c) ∈ r.relabel name := List.mem_map_of_mem hv
    have vLive := CNF.mem_vars.mpr ⟨r,hr,c,hv⟩
    have off₁ : name v ≠ border.1 := fun h => vOff.1 ((offP _ vLive).mpr h)
    have off₂ : name v ≠ border.2 := fun h => vOff.2 ((offQ _ vLive).mpr h)
    exact (closed _ (mem_local.mpr ⟨old,(name u,b),src,here⟩) _ dst).resolve_right (fun h => h.elim off₁ off₂)
  let eligible := ((vertices n).erase p).erase q
  have sub : eligible.image name ⊆ inside.toFinset := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨offq,earlier⟩ := Finset.mem_erase.mp hv
    obtain ⟨offp,on⟩ := Finset.mem_erase.mp earlier
    exact List.mem_toFinset.mpr (connected_two startLive ((mem_vertices positive v).mp on)
      avoidS ⟨offp,offq⟩ inSeed spread)
  have cap := Finset.card_le_card sub
  have injective : Function.Injective name := fun _ _ eq => Nat.add_left_cancel eq
  rw [Finset.card_image_of_injective _ injective] at cap
  have first := erase_cost (vertices n) p
  have second := erase_cost ((vertices n).erase p) q
  change ((vertices n).erase p).card ≤ eligible.card + 1 at second
  have full := vertex_count n
  omega

theorem no_two_port_layout {n k : Nat} (positive : 0 < n) (small : k < 24*n+1) (f : CNF Nat)
    (q : TwoTerminal.Region) : TwoTerminal.valid k (image n f) q = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  have ok := (TwoTerminal.valid_iff ..).mp allowed
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ok.2.2.2.1
  have count := two_port_budget positive (CNF.mem_distinctVars.mp (ok.2.2.2.2.1 hv)) hv
    ok.2.1 ok.2.2.1 ok.2.2.2.2.2.2
  exact (not_le_of_gt small) (count.trans ((List.toFinset_card_le _).trans ok.2.2.2.2.2.1))

theorem two_port_fixed {n k : Nat} (positive : 0 < n) (small : k < 24*n+1) (f : CNF Nat) :
    TwoPortNeutral.prepare k (image n f) = image n f := by
  have empty : TwoPortNeutral.removed k (image n f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v seen
    obtain ⟨ns,hs,_⟩ := List.mem_flatten.mp seen
    obtain ⟨q,hq,_⟩ := List.mem_map.mp hs
    have chosen := (List.mem_filter.mp hq).2
    simp [TwoPortNeutral.accepts,no_two_port_layout positive small f q] at chosen
  simp [TwoPortNeutral.prepare,empty,TwoTerminal.outsideRows,TwoTerminal.touches]

theorem image_size (n : Nat) (f : CNF Nat) : (image n f).length = f.length + 36*n*f.numVars := by
  have each (v : Nat) : (PortedLinearPadding.block (stride n) (table n) v).length = 36*n := by
    simpa [PortedLinearPadding.block,CNF.relabel] using table_size n
  simp [image,PortedLinearPadding.pad,CNF.relabel,List.length_flatMap,each,List.map_const',List.sum_replicate,
    CNF.length_distinctVars,Nat.mul_comm]

open WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure (next next_none dense_no_admissible)
open IncidenceSaturated.Relative.Rounds.LinearFixed
  (hardInput hard_input_shape hard_input_sat hard_input_poly reduce_of_linear_balanced)

theorem image_stalls_joint {n : Nat} (positive : 0 < n) {f : CNF Nat} (linear : HornPair.LinearThree f) :
    next (image n f) = none := by
  have signs := PortedLinearPadding.signs (shape_template positive) f
  have both : PureSweep.BothSigns (image n f) := by
    intro v hv b
    obtain ⟨r,hr,hl,_⟩ := signs v hv b
    exact ⟨r,hr,hl⟩
  exact next_none.mpr ⟨reduce_of_linear_balanced (PortedLinearPadding.linear (shape_template positive) linear) both,
    dense_no_admissible (PortedLinearPadding.dense (shape_template positive) f)⟩

def StalledSAT (cap : Nat) : Set (CNF Nat) := {f |
  HornPair.LinearThree f ∧ next f = none ∧ (∀ b,UniformAutarky.step f b = f) ∧
    TwoPortNeutral.prepare cap f = f ∧ f.Satisfiable}

private def hard (cap : Nat) (f : CNF Nat) : CNF Nat := image (cap+1) (hardInput f)

attribute [local irreducible] image hardInput in
private theorem hard_poly (cap : Nat) : ComputableInPolyTime (hard cap) encCNF encCNF := by
  unfold hard
  exact ComputableInPolyTime.comp (f := image (cap+1)) (g := hardInput)
    (image_poly (cap+1)) hard_input_poly

theorem joint_two_port_npHard (cap : Nat) : NPHard encCNF (StalledSAT cap) := by
  refine ThreeSAT_npHard.trans ⟨hard cap,hard_poly cap,?_⟩
  intro f
  have positive : 0 < cap+1 := Nat.succ_pos _
  have small : cap < 24*(cap+1)+1 := by omega
  have template := shape_template positive
  have lin := (hard_input_shape f).1
  have sat := (image_sat positive (hardInput f)).trans (hard_input_sat f)
  constructor
  · intro yes
    exact ⟨PortedLinearPadding.linear template lin,image_stalls_joint positive lin,
      UniformAutarky.fixed_of_monochromatic (PortedLinearPadding.signs template _),
      two_port_fixed positive small _,sat.mpr yes⟩
  · intro yes
    exact sat.mp yes.2.2.2.2

end CanonicalResidual.ThreeAnchorCube
