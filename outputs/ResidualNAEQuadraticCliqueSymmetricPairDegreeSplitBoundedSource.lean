import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitPriceExhaustion
import ResidualNAEQuadraticCliqueResidualNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

open Iteration (Feasible evalInteger evalInteger_exact)

set_option maxHeartbeats 1800000

def gateNames (es : List Coupling) : List Nat := 0::liveNames es

def gateScale (e : Energy) : Int := (Budget.mass e : Int)+2

def gateAnchor (e : Energy) : Int := gateScale e*(gateNames e.2).length-(e.1+1)

def scaleCharge (k : Int) (d : Nat × Int) : Nat × Int := (d.1,k*d.2)

def scaleInteraction (k : Int) (r : Coupling) : Coupling := (r.1,k*r.2)

def gateCharges (k : Int) (vs : List Nat) : Charges :=
  vs.flatMap fun v => (unaryItems (v,0)).map (scaleCharge k)

def gateInteractions (k : Int) (vs : List Nat) : List Coupling :=
  vs.flatMap fun v => (localBonds (v,0)).map (scaleInteraction k)

def renamedInteraction (r : Coupling) : Coupling := ((valueVertex r.1.1,valueVertex r.1.2),r.2)

def activateEnergy (e : Energy) : Model :=
  ((0,gateAnchor e)::gateCharges (gateScale e) (gateNames e.2),
    e.2.map renamedInteraction++gateInteractions (gateScale e) (gateNames e.2))

private def gateItems (es : List Coupling) : List VertexWeight := (gateNames es).map (fun v => (v,0))

private theorem local_gate_read (k : Int) (s : Nat → Int) (vs : List Nat) :
    (List.map (unary s) (gateCharges k vs)).sum+(List.map (bond s) (gateInteractions k vs)).sum =
    k*localCosts (vs.map (fun v => (v,0))) s := by
  induction vs with
  | nil => simp [gateCharges,gateInteractions,localCosts]
  | cons v tail ih =>
    simp only [gateCharges,gateInteractions,List.flatMap_cons,unaryItems,localBonds,List.map_cons,List.map_nil,
      List.map_append,List.sum_append,List.sum_cons,List.sum_nil,scaleCharge,scaleInteraction,unary,bond,
      Int.natCast_zero,zero_pow (by decide : (2 : Nat) ≠ 0),zero_add] at ih ⊢
    change _ = k*(s (valueVertex v)^2+localCost (s 0) (s (valueVertex v)) (s (plusVertex v)) (s (minusVertex v))+
      localCosts (tail.map (fun v => (v,0))) s)
    unfold localCost
    linarith only [ih,show
      k*(s (valueVertex v)^2+2*((s (plusVertex v))^2+(s (minusVertex v))^2-
        (s 0+s (valueVertex v))*s (plusVertex v)-(s 0-s (valueVertex v))*s (minusVertex v))) =
      (k*1)*(s (valueVertex v))^2+k*2*(s (plusVertex v))^2+k*2*(s (minusVertex v))^2+
        (k*(-2))*s 0*s (plusVertex v)+(k*(-2))*s 0*s (minusVertex v)+
        (k*(-2))*s (valueVertex v)*s (plusVertex v)+(k*2)*s (valueVertex v)*s (minusVertex v) by ring]

theorem activated_cost (e : Energy) (s : Nat → Int) :
    energy (activateEnergy e) s = integerQuadratic e.2 (fun v => s (valueVertex v))+
      gateAnchor e*(s 0)^2+gateScale e*localCosts (gateItems e.2) s := by
  have raw : (List.map (bond s) (e.2.map renamedInteraction)).sum = integerQuadratic e.2 (fun v => s (valueVertex v)) := by
    simp only [integerQuadratic,List.map_map,Function.comp_def,bond,renamedInteraction]
  have localRead := local_gate_read (gateScale e) s (gateNames e.2)
  change _ = gateScale e*localCosts (gateItems e.2) s at localRead
  simp only [energy,activateEnergy,List.map_cons,List.sum_cons,List.map_append,List.sum_append,raw]
  change gateAnchor e*(s 0)^2 + _ + (_+_) = _
  omega

private theorem live_gate_item {es : List Coupling} {v : Nat} (hv : v ∈ liveNames es) : (v,0) ∈ gateItems es :=
  List.mem_map_of_mem (List.mem_cons_of_mem _ hv)

private theorem gate_size (es : List Coupling) : (gateItems es).length = (gateNames es).length := by
  simp only [gateItems,List.length_map]

private theorem gate_mass_bound (e : Energy) : -(Budget.edgeMass e.2 : Int)+gateScale e-(e.1+1) ≥ 0 := by
  have target : e.1 ≤ (e.1.natAbs : Int) := Int.le_natAbs
  simp only [gateScale,Budget.mass,Int.natCast_add]
  omega

private theorem gate_scale_positive (e : Energy) : 0 < gateScale e := by unfold gateScale; omega

private theorem active_item_if_nonzero {ws : List VertexWeight} {s : Nat → Int} {p : VertexWeight}
    (hp : p ∈ ws) (nonzero : s (valueVertex p.1) ≠ 0) : 1 ≤ activeCount ws s := by
  have sq : 0 < (s (valueVertex p.1))^2 := sq_pos_of_ne_zero nonzero
  have part := List.single_le_sum (fun (x : Int) hx => by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg (s (valueVertex v.1))) _ (List.mem_map_of_mem (f := fun v => (s (valueVertex v.1))^2) hp)
  change (s (valueVertex p.1))^2 ≤ activeCount ws s at part
  omega

private theorem negative_activated_read {e : Energy} {s : Nat → Int} (ternary : Ternary s)
    (neg : energy (activateEnergy e) s < 0) :
    (s 0)^2 = 1 ∧ (∀ v ∈ liveNames e.2, s (valueVertex v) ≠ 0) ∧
      integerQuadratic e.2 (fun v => s (valueVertex v)) ≤ e.1 := by
  let ws := gateItems e.2
  let k := gateScale e
  let z := fun v => s (valueVertex v)
  let q := integerQuadratic e.2 z
  let g := localCosts ws s
  have edgeLow : -(Budget.edgeMass e.2 : Int) ≤ q := by
    have low := weak_bound z (fun v => ternary (valueVertex v)) ([],e.2)
    simp only [energy,List.map_nil,List.sum_nil,zero_add,magnitude] at low
    exact low
  have scale : 0 < k := gate_scale_positive e
  have margin : -(Budget.edgeMass e.2 : Int)+k-(e.1+1) ≥ 0 := gate_mass_bound e
  have root : (s 0)^2 = 0 ∨ (s 0)^2 = 1 := by
    rcases ternary 0 with h | h | h <;> norm_num [h]
  have gadgetBound := costs_bound ws ternary root
  rw [activated_cost] at neg
  change q + gateAnchor e*(s 0)^2+k*g < 0 at neg
  change (if (s 0)^2 = 0 then activeCount ws s else -activeCount ws s) ≤ g at gadgetBound
  have on : (s 0)^2 = 1 := by
    rcases root with off | on
    · rw [off,mul_zero,add_zero] at neg
      simp only [off] at gadgetBound
      have any : ∃ v ∈ liveNames e.2, z v ≠ 0 := by
        by_contra absent
        have rawZero : q = 0 := by
          unfold q integerQuadratic
          rw [show e.2.map _ = e.2.map (fun _ => (0:Int)) from List.map_congr_left (fun r hr => by
            have live : r.1.1 ∈ liveNames e.2 := Iteration.live_hit.mpr ⟨r,hr,.inl rfl⟩
            have off : z r.1.1 = 0 := by by_contra nz; exact absent ⟨_,live,nz⟩
            rw [off,mul_zero,zero_mul])]
          simp
        have nonneg : 0 ≤ activeCount ws s := List.sum_nonneg (fun x hx => by
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
          exact sq_nonneg _)
        have low : 0 ≤ k*g := mul_nonneg scale.le (nonneg.trans gadgetBound)
        omega
      obtain ⟨v,hv,nz⟩ := any
      have one := active_item_if_nonzero (s := s) (live_gate_item hv) nz
      have large : k ≤ k*g := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one.trans gadgetBound) scale.le
      have base : -(Budget.edgeMass e.2 : Int) + k ≥ 0 := by
        change -(Budget.edgeMass e.2 : Int) + ((Budget.mass e : Int)+2) ≥ 0
        rw [Budget.mass,Int.natCast_add]
        omega
      omega
    · exact on
  rw [on,mul_one] at neg
  simp only [on,Int.one_ne_zero,ite_false] at gadgetBound
  have rearranged : q - e.1 - 1 + k*((ws.length : Int)+g) < 0 := by
    have shift : gateAnchor e = k*(ws.length : Int)-(e.1+1) := by simp only [gateAnchor,k,ws,gate_size]
    rw [shift] at neg
    rw [mul_add]
    omega
  refine ⟨on,?_,?_⟩
  · intro v hv zero
    have miss := count_lt ternary (live_gate_item hv) zero
    change activeCount ws s < (ws.length : Int) at miss
    have gap : 1 ≤ (ws.length : Int)+g := by omega
    have paying : k ≤ k*((ws.length : Int)+g) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left gap scale.le
    omega
  · have count := count_le ws ternary
    have remains : 0 ≤ k*((ws.length : Int)+g) := mul_nonneg scale.le (by omega)
    change q ≤ e.1
    omega

theorem activated_negative_iff (e : Energy) :
    (∃ s, Ternary s ∧ energy (activateEnergy e) s < 0) ↔ Feasible e := by
  have threshold (a : Nat → Bool) : energyCost a e.2 ≤ (e.1 : ℚ) ↔ evalInteger e.2 a ≤ e.1 := by
    rw [← evalInteger_exact]
    exact Int.cast_le
  constructor
  · rintro ⟨s,ternary,neg⟩
    obtain ⟨_,active,low⟩ := negative_activated_read ternary neg
    let a := fun v => s (valueVertex v) == 1
    have read (v : Nat) (hv : v ∈ liveNames e.2) : s (valueVertex v) = integerSpin (a v) := by
      rcases ternary (valueVertex v) with h | h | h
      · simp [a,h,integerSpin]
      · exact (active v hv h).elim
      · simp [a,h,integerSpin]
    have cost : integerQuadratic e.2 (fun v => s (valueVertex v)) = evalInteger e.2 a := by
      rw [← integer_quadratic_bool]
      unfold integerQuadratic
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      dsimp only
      rw [read r.1.1 (Iteration.live_hit.mpr ⟨r,hr,.inl rfl⟩),read r.1.2 (Iteration.live_hit.mpr ⟨r,hr,.inr rfl⟩)]
    exact ⟨a,(threshold a).mpr (cost ▸ low)⟩
  · rintro ⟨a,ha⟩
    refine ⟨witness a,witness_ternary a,?_⟩
    have cost : integerQuadratic e.2 (fun v => witness a (valueVertex v)) = evalInteger e.2 a := by
      have eq : (fun v => witness a (valueVertex v)) = fun v => integerSpin (a v) := funext (fun v => (sample a v).1)
      rw [eq,integer_quadratic_bool]
    have root : witness a 0 = 1 := rfl
    have low := (threshold a).mp ha
    rw [activated_cost,cost,root,witness_local_costs,gate_size,one_pow,mul_one,gateAnchor,mul_neg]
    omega

theorem activated_positive (e : Energy) : ∀ d ∈ (activateEnergy e).1, 0 < d.2 := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | gadgets
  · have h : 1 ≤ ((gateNames e.2).length : Int) := by simp [gateNames]
    have g := gate_scale_positive e
    have target : e.1 ≤ (e.1.natAbs : Int) := Int.le_natAbs
    have lower : e.1+1 < gateScale e := by simp only [gateScale,Budget.mass,Int.natCast_add]; omega
    have enough := mul_le_mul_of_nonneg_left h g.le
    rw [mul_one] at enough
    change 0 < gateAnchor e
    unfold gateAnchor
    omega
  · obtain ⟨v,_,found⟩ := List.mem_flatMap.mp gadgets
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp found
    have g := gate_scale_positive e
    simp only [unaryItems,List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [scaleCharge,g]

theorem activated_proper {e : Energy} (proper : ∀ r ∈ e.2, r.1.1 ≠ r.1.2) :
    ∀ r ∈ (activateEnergy e).2, r.1.1 ≠ r.1.2 := by
  intro r hr
  rcases List.mem_append.mp hr with original | gadgets
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp original
    have off := proper c hc
    simp only [renamedInteraction,valueVertex]
    omega
  · obtain ⟨v,_,found⟩ := List.mem_flatMap.mp gadgets
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp found
    simp only [localBonds,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [scaleInteraction,valueVertex,plusVertex,minusVertex]

theorem activated_anchor_live (e : Energy) : 0 ∈ vertices (activateEnergy e) :=
  node_of_unit (r := (0,gateAnchor e)) (show (0,gateAnchor e) ∈ (activateEnergy e).1 from List.mem_cons_self)

theorem activated_span (e : Energy) : 3 ≤ span (activateEnergy e) := by
  have bond : ((0,plusVertex 0),gateScale e*(-2)) ∈ (activateEnergy e).2 := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨0,List.mem_cons_self,List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩⟩)
  have nonempty := List.length_pos_of_mem bond
  unfold span
  omega

theorem activated_output_exact (e : Energy) : Feasible (output (activateEnergy e)).1 ↔ Feasible e :=
  (output_exact (activateEnergy e)).trans (activated_negative_iff e)

#print axioms activated_cost
#print axioms activated_negative_iff
#print axioms activated_positive
#print axioms activated_proper
#print axioms activated_output_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
