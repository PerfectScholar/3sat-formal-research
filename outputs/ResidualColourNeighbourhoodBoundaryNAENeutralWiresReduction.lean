import ResidualColourNeighbourhoodBoundaryNAENeutralWires
import ResidualColourNeighbourhoodBoundaryNAEJointFixed

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19000
set_option maxHeartbeats 2500000

def port (x : Nat) : Nat := 2*x+3
def copy (x : Nat) : Nat := 2*x+4
def header : Formula := wire 0 1 2
def links (x : Nat) : Formula := wire 0 1 (port x) ++ wire (port x) (copy x) 0
def wired (f : Formula) : Formula := header ++ (f.relabel port ++ f.distinctVars.flatMap links)

theorem port_injective : Function.Injective port := by
  intro x y eq
  unfold port at eq
  omega

theorem wired_shape {f : Formula} (width : f.IsExactThreeDistinct) : (wired f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with first | rest
  · exact wire_shape (by decide : 0 ≠ 1) (by decide : 0 ≠ 2) (by decide : 1 ≠ 2) r first
  · rcases List.mem_append.mp rest with src | shell
    · exact JointFixed.relabel_ternary port port_injective width r src
    · obtain ⟨x,_,fromVar⟩ := List.mem_flatMap.mp shell
      rcases List.mem_append.mp fromVar with near | far
      · exact wire_shape (by decide : 0 ≠ 1) (by unfold port; omega : 0 ≠ port x)
          (by unfold port; omega : 1 ≠ port x) r near
      · exact wire_shape (by unfold port copy; omega : port x ≠ copy x)
          (by unfold port; omega : port x ≠ 0) (by unfold copy; omega : copy x ≠ 0) r far

private theorem header_inside (f : Formula) : header ⊆ wired f := fun _ used => List.mem_append_left _ used

private theorem links_inside {f : Formula} {x : Nat} (live : x ∈ f.distinctVars) : links x ⊆ wired f :=
  fun _ used => List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,live,used⟩))

theorem fan_to_anchor {f : Formula} {x : Nat} (live : x ∈ f.distinctVars) : wire 0 1 (port x) ⊆ wired f :=
  fun _ used => links_inside live (List.mem_append_left _ used)

theorem anchor_to_fan {f : Formula} {x : Nat} (live : x ∈ f.distinctVars) : wire (port x) (copy x) 0 ⊆ wired f :=
  fun _ used => links_inside live (List.mem_append_right _ used)

private theorem in_wire_vars {u v z x : Nat} : x ∈ (wire u v z).vars ↔ x = u ∨ x = v ∨ x = z := by
  simp [wire,vars_cons,vars_nil]
  tauto

theorem wired_anchor_active {f : Formula} {h : List Nat} {a : Nat → Bool} (cert : Supported (wired f) h a)
    {x : Nat} (live : x ∈ (wired f).vars) (inside : x ∈ h) : 0 ∈ h := by
  rw [wired,vars_append,vars_append] at live
  rcases List.mem_append.mp live with top | tail
  · have hit : 0 ∈ h ∨ 1 ∈ h ∨ 2 ∈ h := by
      rcases (in_wire_vars.mp top) with rfl | rfl | rfl
      · exact .inl inside
      · exact .inr (.inl inside)
      · exact .inr (.inr inside)
    exact (wire_forces (subset_supported (header_inside f) cert) hit).1
  · rcases List.mem_append.mp tail with main | added
    · rw [JointFixed.variable_relabel] at main
      obtain ⟨before,src,rfl⟩ := List.mem_map.mp main
      exact (wire_forces (subset_supported (fan_to_anchor (CNF.mem_distinctVars.mpr src)) cert) (.inr (.inr inside))).1
    · obtain ⟨r,here,b,inRow⟩ := CNF.mem_vars.mp added
      obtain ⟨v,listed,block⟩ := List.mem_flatMap.mp here
      have localName : x ∈ (links v).vars := CNF.mem_vars.mpr ⟨r,block,b,inRow⟩
      rw [links,vars_append] at localName
      have certTo := subset_supported (fan_to_anchor listed) cert
      rcases List.mem_append.mp localName with left | right
      · rcases in_wire_vars.mp left with rfl | rfl | rfl
        · exact inside
        · exact (wire_forces certTo (.inr (.inl inside))).1
        · exact (wire_forces certTo (.inr (.inr inside))).1
      · rcases in_wire_vars.mp right with rfl | rfl | rfl
        · exact (wire_forces certTo (.inr (.inr inside))).1
        · have picked := (wire_forces (subset_supported (anchor_to_fan listed) cert) (.inr (.inl inside))).1
          exact (wire_forces certTo (.inr (.inr picked))).1
        · exact inside

theorem wired_forces_ports {f : Formula} {h : List Nat} {a : Nat → Bool} (cert : Supported (wired f) h a)
    (anchor : 0 ∈ h) {v : Nat} (live : v ∈ f.vars) : port v ∈ h ∧ copy v ∈ h := by
  have force := wire_forces (subset_supported (anchor_to_fan (CNF.mem_distinctVars.mpr live)) cert) (.inr (.inr anchor))
  exact ⟨force.1,force.2.1⟩

theorem wired_domain_lower_bound {f : Formula} {h : List Nat} {a : Nat → Bool} (cert : Supported (wired f) h a)
    (seed : ∃ x ∈ (wired f).vars, x ∈ h) : 2 * f.numVars + 2 ≤ h.dedup.length := by
  obtain ⟨x,live,inside⟩ := seed
  have anchor := wired_anchor_active cert live inside
  have other := (wire_forces (subset_supported (header_inside f) cert) (.inl anchor)).2.1
  let left := f.distinctVars.map port
  let right := f.distinctVars.map copy
  have copyInject : Function.Injective copy := by intro x y eq; unfold copy at eq; omega
  have apart : (left ++ right).Nodup := by
    refine List.nodup_append.mpr ⟨(CNF.nodup_distinctVars f).map port_injective,
      (CNF.nodup_distinctVars f).map copyInject,?_⟩
    intro u atLeft v atRight eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp atLeft
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp atRight
    unfold port copy at eq
    omega
  have large {n : Nat} (used : n ∈ left ++ right) : 3 ≤ n := by
    rcases List.mem_append.mp used with first | second
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp first
      unfold port
      omega
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp second
      unfold copy
      omega
  let chosen := 0 :: 1 :: (left ++ right)
  have distinct : chosen.Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun yes => ?_,apart⟩⟩
    · intro yes
      rcases List.mem_cons.mp yes with bad | seen
      · contradiction
      · have atLeast := large seen
        omega
    · have atLeast := large yes
      omega
  have covered : chosen ⊆ h.dedup := by
    intro n used
    apply List.mem_dedup.mpr
    rcases List.mem_cons.mp used with rfl | tail
    · exact anchor
    · rcases List.mem_cons.mp tail with rfl | later
      · exact other
      · rcases List.mem_append.mp later with first | second
        · obtain ⟨v,old,rfl⟩ := List.mem_map.mp first
          exact (wired_forces_ports cert anchor (CNF.mem_distinctVars.mp old)).1
        · obtain ⟨v,old,rfl⟩ := List.mem_map.mp second
          exact (wired_forces_ports cert anchor (CNF.mem_distinctVars.mp old)).2
  have count := distinct.length_le_of_subset covered
  simp only [chosen,List.length_cons,List.length_append,left,right,List.length_map,CNF.length_distinctVars] at count
  omega

def lift (a : Nat → Bool) (x : Nat) : Bool := if x < 3 then false else a ((x-3)/2)

theorem lift_port (a : Nat → Bool) (x : Nat) : lift a (port x) = a x := by
  have large : ¬ port x < 3 := by unfold port; omega
  have read : (port x - 3)/2 = x := by unfold port; omega
  simp [lift,large,read]

theorem lift_copy (a : Nat → Bool) (x : Nat) : lift a (copy x) = a x := by
  have large : ¬ copy x < 3 := by unfold copy; omega
  have read : (copy x - 3)/2 = x := by unfold copy; omega
  simp [lift,large,read]

private theorem wired_extension (f : Formula) (a : Nat → Bool) (good : f.evalNAE a = true) :
    (wired f).evalNAE (lift a) = true := by
  have restrict : lift a ∘ port = a := funext (lift_port a)
  have main : (f.relabel port).evalNAE (lift a) = true := by rwa [CNF.evalNAE_relabel,restrict]
  apply (models_iff ..).mpr
  intro r used
  rcases List.mem_append.mp used with top | rest
  · exact (models_iff ..).mp ((wire_exact 0 1 2 (lift a)).mpr rfl) r top
  · rcases List.mem_append.mp rest with src | added
    · exact (models_iff ..).mp main r src
    · obtain ⟨x,_,here⟩ := List.mem_flatMap.mp added
      rcases List.mem_append.mp here with first | second
      · exact (models_iff ..).mp ((wire_exact 0 1 (port x) (lift a)).mpr rfl) r first
      · have equal : lift a (port x) = lift a (copy x) := by rw [lift_port,lift_copy]
        exact (models_iff ..).mp ((wire_exact ..).mpr equal) r second

theorem wired_project (f : Formula) (a : Nat → Bool) :
    (∃ b : Nat → Bool, b ∘ port = a ∧ (wired f).evalNAE b = true) ↔ f.evalNAE a = true := by
  constructor
  · rintro ⟨b,same,model⟩
    have body : (f.relabel port).evalNAE b = true := (models_iff ..).mpr
      (fun r used => (models_iff ..).mp model r (List.mem_append_right _ (List.mem_append_left _ used)))
    rwa [CNF.evalNAE_relabel,same] at body
  · intro good
    exact ⟨lift a,funext (lift_port a),wired_extension f a good⟩

theorem sats_autarky {f : Formula} (satisfies : f.NAESatisfiable) : HasAutarky (wired f) := by
  obtain ⟨a,model⟩ := satisfies
  have wiredModel := (models_iff ..).mp (wired_extension f a model)
  have live : 0 ∈ (wired f).vars := CNF.mem_vars.mpr
    ⟨[(0,true),(1,false),(2,true)],header_inside f (by simp [header,wire]),true,by simp⟩
  refine ⟨(wired f).distinctVars,lift a,⟨0,live,CNF.mem_distinctVars.mpr live⟩,?_⟩
  intro r found
  have listed := (TwoTerminal.mem_local.mp found).1
  have all : RetainedBoundary.interior (wired f).distinctVars r = r := by
    apply List.filter_eq_self.mpr
    intro l used
    exact List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,listed,l.2,used⟩))
  rw [all]
  exact wiredModel r listed

theorem autarky_sats {f : Formula} (nonempty : ∀ r ∈ f, r ≠ [])
    (found : HasAutarky (wired f)) : f.NAESatisfiable := by
  obtain ⟨h,b,⟨x,live,inside⟩,cert⟩ := found
  have anchor := wired_anchor_active cert live inside
  have withPorts {r : Row} (listed : r ∈ f) {l : Lit} (used : l ∈ r) : port l.1 ∈ h :=
    (wired_forces_ports cert anchor (CNF.mem_vars.mpr ⟨r,listed,l.2,used⟩)).1
  have g : (f.relabel port).evalNAE b = true := by
    apply (models_iff ..).mpr
    intro r raw
    obtain ⟨src,listed,rfl⟩ := List.mem_map.mp raw
    obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ (nonempty src listed)
    have inFull : src.relabel port ∈ wired f := List.mem_append_right _ (List.mem_append_left _ raw)
    have inPart := TwoTerminal.mem_local.mpr ⟨inFull,Prod.map port id l,List.mem_map_of_mem used,withPorts listed used⟩
    have all : RetainedBoundary.interior h (src.relabel port) = src.relabel port := by
      apply List.filter_eq_self.mpr
      intro l used
      obtain ⟨orig,inSrc,rfl⟩ := List.mem_map.mp used
      exact List.contains_iff_mem.mpr (withPorts listed inSrc)
    simpa only [all] using cert _ inPart
  exact ⟨b ∘ port,by simpa only [CNF.evalNAE_relabel] using g⟩

theorem wired_autarky_iff {f : Formula} (width : f.IsExactThreeDistinct) : HasAutarky (wired f) ↔ f.NAESatisfiable := by
  refine ⟨autarky_sats ?_,sats_autarky⟩
  intro r used empty
  have size := (width r used).1
  simp [empty] at size

#print axioms wired_shape
#print axioms wired_anchor_active
#print axioms wired_domain_lower_bound
#print axioms wired_project
#print axioms wired_autarky_iff

end CanonicalResidual.NAE.LowOccurrence.NeutralWires
