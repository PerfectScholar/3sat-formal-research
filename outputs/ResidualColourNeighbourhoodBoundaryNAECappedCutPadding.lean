import ResidualColourNeighbourhoodBoundaryNAEAffineSubsumptionNative
import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientClosureHardness

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut

open Cslib.Logic.PL Cslib.Complexity
open FiveBoundary (Names)

set_option maxRecDepth 21500
set_option maxHeartbeats 6200000

def pairCount (pins : Nat) : Nat := pins / 2 + 1

def hubCount (pins : Nat) : Nat := 2 * pairCount pins

def reserveCount (pins cap : Nat) : Nat := max (pins + 1) (pins + cap + 1 - hubCount pins)

def offset (pins cap : Nat) : Nat := hubCount pins + reserveCount pins cap

theorem hubs_enough (pins : Nat) : pins < hubCount pins := by
  unfold hubCount pairCount
  omega

theorem reserve_enough (pins cap : Nat) : pins < reserveCount pins cap := by
  unfold reserveCount
  omega

theorem ground_enough (pins cap : Nat) : pins + cap < offset pins cap := by
  unfold offset reserveCount
  omega

def rename (pins cap x : Nat) : Nat := x + offset pins cap

theorem rename_injective (pins cap : Nat) : Function.Injective (rename pins cap) := by
  intro x y h
  unfold rename at h
  omega

def shifted (pins cap : Nat) (f : Formula) : Formula := f.relabel (rename pins cap)

def reserves (pins cap : Nat) : Names := (List.range (reserveCount pins cap)).map (fun x => hubCount pins + x)

theorem reserves_unique (pins cap : Nat) : (reserves pins cap).Nodup := by
  exact (List.nodup_range).map (fun _ _ eq => Nat.add_left_cancel eq)

theorem reserves_length (pins cap : Nat) : (reserves pins cap).length = reserveCount pins cap := by
  simp [reserves]

theorem mem_reserves {pins cap x : Nat} :
    x ∈ reserves pins cap ↔ hubCount pins ≤ x ∧ x < offset pins cap := by
  constructor
  · intro h
    obtain ⟨i,listed,rfl⟩ := List.mem_map.mp h
    have bound := List.mem_range.mp listed
    unfold offset
    omega
  · rintro ⟨floor,ceiling⟩
    refine List.mem_map.mpr ⟨x-hubCount pins,List.mem_range.mpr ?_,by omega⟩
    unfold offset at ceiling
    omega

def workers (pins cap : Nat) (f : Formula) : Names :=
  reserves pins cap ++ (shifted pins cap f).distinctVars

def spoke (x i : Nat) : Row := [(x,true),(2*i,true),(2*i+1,true)]

def padding (pins cap : Nat) (f : Formula) : Formula :=
  (workers pins cap f).flatMap (fun x => (List.range (pairCount pins)).map (spoke x))

def pad (pins cap : Nat) (f : Formula) : Formula := shifted pins cap f ++ padding pins cap f

theorem mem_spoke {pins cap : Nat} {f : Formula} {x i : Nat}
    (worker : x ∈ workers pins cap f) (pair : i < pairCount pins) :
    spoke x i ∈ pad pins cap f :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨x,worker,List.mem_map_of_mem (List.mem_range.mpr pair)⟩)

theorem worker_floor {pins cap : Nat} {f : Formula} {x : Nat} (seen : x ∈ workers pins cap f) :
    hubCount pins ≤ x := by
  rcases List.mem_append.mp seen with reserve | shiftedName
  · exact (mem_reserves.mp reserve).1
  · have live := CNF.mem_distinctVars.mp shiftedName
    obtain ⟨r,listed,b,hl⟩ := CNF.mem_vars.mp live
    obtain ⟨source,_,rfl⟩ := List.mem_map.mp listed
    obtain ⟨lit,_,eq⟩ := List.mem_map.mp hl
    have fact := congrArg Prod.fst eq
    change rename pins cap lit.1 = x at fact
    unfold rename offset at fact
    omega

theorem live_worker {pins cap : Nat} {f : Formula} {x : Nat}
    (live : x ∈ (pad pins cap f).vars) (floor : hubCount pins ≤ x) : x ∈ workers pins cap f := by
  obtain ⟨r,listed,b,atRow⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp listed with source | extra
  · exact List.mem_append_right _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,source,b,atRow⟩))
  · obtain ⟨w,seen,inSpokes⟩ := List.mem_flatMap.mp extra
    obtain ⟨i,index,rfl⟩ := List.mem_map.mp inSpokes
    have small := List.mem_range.mp index
    have xname := List.mem_map_of_mem (f := Prod.fst) atRow
    simp only [spoke,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at xname
    rcases xname with rfl | eq | eq
    · exact seen
    · unfold hubCount at floor
      omega
    · unfold hubCount at floor
      omega

theorem worker_live {pins cap : Nat} {f : Formula} {x : Nat} (seen : x ∈ workers pins cap f) :
    x ∈ (pad pins cap f).vars :=
  CNF.mem_vars.mpr ⟨spoke x 0,mem_spoke seen (by simp [pairCount]),true,by simp [spoke]⟩

/-- Every worker shares an incidence row with every hub, irrespective of the other hub in that row. -/
theorem meets_hub {pins cap : Nat} {f : Formula} {x h : Nat}
    (worker : x ∈ workers pins cap f) (hub : h < hubCount pins) :
    ∃ r ∈ pad pins cap f, (x,true) ∈ r ∧ (h,true) ∈ r := by
  have pair : h / 2 < pairCount pins := by unfold hubCount at hub; omega
  refine ⟨spoke x (h/2),mem_spoke worker pair,by simp [spoke],?_⟩
  have coordinate : h = 2*(h/2) ∨ h = 2*(h/2)+1 := by omega
  simp only [spoke,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true]
  exact .inr coordinate

theorem ground_live (pins cap : Nat) (f : Formula) {x : Nat} (small : x < offset pins cap) :
    x ∈ (pad pins cap f).vars := by
  by_cases hub : x < hubCount pins
  · have reserve : hubCount pins ∈ reserves pins cap :=
      mem_reserves.mpr ⟨le_rfl,by unfold offset; have enough := reserve_enough pins cap; omega⟩
    obtain ⟨r,used,_,hit⟩ := meets_hub (f := f) (List.mem_append_left _ reserve) hub
    exact CNF.mem_vars.mpr ⟨r,used,true,hit⟩
  · exact worker_live (List.mem_append_left _ (mem_reserves.mpr ⟨by omega,small⟩))

theorem pad_has_spoke (pins cap : Nat) (f : Formula) : ∃ row ∈ pad pins cap f, row.length = 3 := by
  have reserve : hubCount pins ∈ reserves pins cap :=
    mem_reserves.mpr ⟨le_rfl,by unfold offset; have enough := reserve_enough pins cap; omega⟩
  exact ⟨spoke (hubCount pins) 0,mem_spoke (List.mem_append_left _ reserve) (by simp [pairCount]),rfl⟩

theorem pad_shape {pins cap : Nat} {f : Formula} (shape : f.IsExactThreeDistinct) :
    (pad pins cap f).IsExactThreeDistinct := by
  intro r listed
  rcases List.mem_append.mp listed with first | extra
  · obtain ⟨source,used,rfl⟩ := List.mem_map.mp first
    refine ⟨by simpa using (shape source used).1,?_⟩
    have names : (source.relabel (rename pins cap)).map Prod.fst =
        (source.map Prod.fst).map (rename pins cap) := by
      simp [Clause.relabel,List.map_map,Function.comp_def]
    rw [names]
    exact (shape source used).2.map (rename_injective pins cap)
  · obtain ⟨x,seen,pair⟩ := List.mem_flatMap.mp extra
    obtain ⟨i,index,rfl⟩ := List.mem_map.mp pair
    have near := List.mem_range.mp index
    have floor := worker_floor seen
    have x₀ : x ≠ 2*i := by unfold hubCount at floor; omega
    have x₁ : x ≠ 2*i+1 := by unfold hubCount at floor; omega
    simp [Clause.IsExactThreeDistinct,spoke,x₀,x₁]

theorem pad_positive {pins cap : Nat} {f : Formula} (positive : OneSAT.positiveCheck f = true) :
    OneSAT.positiveCheck (pad pins cap f) = true := by
  have source := (OneSAT.positiveCheck_iff f).mp positive
  apply (OneSAT.positiveCheck_iff _).mpr
  intro r listed l used
  rcases List.mem_append.mp listed with first | extra
  · obtain ⟨row,seen,rfl⟩ := List.mem_map.mp first
    obtain ⟨lit,atRow,rfl⟩ := List.mem_map.mp used
    exact source row seen lit atRow
  · obtain ⟨x,_,pair⟩ := List.mem_flatMap.mp extra
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp pair
    simp only [spoke,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> rfl

def extend (pins cap : Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v < hubCount pins then decide (v % 2 = 1) else a (v-offset pins cap)

theorem extend_renamed (pins cap : Nat) (a : Nat → Bool) (x : Nat) :
    extend pins cap a (rename pins cap x) = a x := by
  have beyond : ¬ rename pins cap x < hubCount pins := by unfold rename offset; omega
  rw [extend,ite_eq_right beyond]
  simp [rename]

theorem extend_spoke {pins cap : Nat} (a : Nat → Bool) {x i : Nat} (pair : i < pairCount pins) :
    Mix (extend pins cap a) (spoke x i) := by
  have hub₀ : 2*i < hubCount pins := by unfold hubCount; omega
  have hub₁ : 2*i+1 < hubCount pins := by unfold hubCount; omega
  have odd : (2*i+1) % 2 = 1 := by omega
  simp [spoke,Mix,Clause.eval_cons,Literal.eval,extend,hub₀,hub₁,odd]

theorem pad_sat (pins cap : Nat) (f : Formula) :
    (pad pins cap f).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨a,good⟩
    have kept := (FourBoundary.Affine.Joint.Mixed.nae_append ..).mp good
    exact ⟨a ∘ rename pins cap,by simpa [shifted] using kept.1⟩
  · rintro ⟨a,model⟩
    refine ⟨extend pins cap a,(FourBoundary.Affine.Joint.Mixed.nae_append ..).mpr ⟨?_,?_⟩⟩
    · have same : extend pins cap a ∘ rename pins cap = a := funext (extend_renamed pins cap a)
      simpa [shifted,same] using model
    · apply (models_iff ..).mpr
      intro r used
      obtain ⟨x,_,pair⟩ := List.mem_flatMap.mp used
      obtain ⟨i,listed,rfl⟩ := List.mem_map.mp pair
      exact extend_spoke a (List.mem_range.mp listed)

#print axioms pad_shape
#print axioms pad_positive
#print axioms pad_sat
#print axioms meets_hub
#print axioms ground_live

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut
