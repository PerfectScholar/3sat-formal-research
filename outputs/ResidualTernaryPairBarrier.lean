import ResidualTernaryPairEvidence
import ResidualDenseSwitchLinks
import ResidualParityBarrier

/-! A dense image corroborates equality throughout the graph and refutes both orientations. -/
namespace CanonicalResidual.TernaryPairEvidence

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseCore (complete link shift pairSign)
open SignedAttachments (attach address address_occurs)
open ParityReach (Mark Problem Reach anchored)

private theorem witness_hub_bit {f : CNF Nat} {v t : Nat} {b : Bool}
    (used : ((0,v,b),t) ∈ witnesses (complete f)) : b = false := by
  obtain ⟨r,hr,hit⟩ := (witnesses_iff ..).mp used
  obtain ⟨_,a,ha,c,hc,d,hd,_,_,_,same⟩ := (rowWitness_iff ..).mp hit
  have zero : a.1 = 0 := (congrArg (fun w : Witness => w.1.1) same).symm
  have atHub : (0,a.2) ∈ r := by rw [← zero]; exact ha
  have phase : b = (a.2 ^^ c.2) := congrArg (fun w : Witness => w.1.2.2) same
  obtain ⟨u,_,w,_,_,rfl⟩ := DenseSwitchRecovery.raw_link hr atHub
  have signA := (DenseCore.mem_link.mp atHub).1
  have signC := (DenseCore.mem_link.mp (show (c.1,c.2) ∈ link u w from hc)).1
  rw [signA,signC] at phase
  simpa using phase

private theorem link_witness {f : CNF Nat} {u v : Nat} (hu : u ∈ (attach f).vars)
    (hv : v ∈ (attach f).vars) (apart : u ≠ v) :
    ((0,shift u,false),shift v) ∈ witnesses (complete f) := by
  let b := pairSign u v
  apply (witnesses_iff ..).mpr
  refine ⟨link u v,DenseCore.link_used hu hv apart,(rowWitness_iff ..).mpr ?_⟩
  refine ⟨rfl,(0,b),DenseCore.mem_link.mpr ⟨rfl,Or.inl rfl⟩,
    (shift u,b),DenseCore.mem_link.mpr ⟨rfl,Or.inr (Or.inl rfl)⟩,
    (shift v,b),DenseCore.mem_link.mpr ⟨rfl,Or.inr (Or.inr rfl)⟩,?_,?_,?_,?_⟩
  · exact Ne.symm (DenseCore.shift_ne_zero _)
  · exact Ne.symm (DenseCore.shift_ne_zero _)
  · exact fun eq => apart (DenseCore.shift_injective eq)
  · simp

theorem dense_hub_edge {f : CNF Nat} (roots : DenseCore.HasTwoRoots f)
    {u : Nat} (hu : u ∈ (attach f).vars) : (0,shift u,false) ∈ evidence (complete f) := by
  obtain ⟨root,hr,i,rfl⟩ := SignedAttachments.vars_address f hu
  have outside : ∃ w ∈ f.distinctVars, root ≠ w := by
    obtain ⟨x,hx,y,hy,xy⟩ := roots
    by_cases same : root = x
    · exact ⟨y,hy,fun bad => xy (same.symm.trans bad)⟩
    · exact ⟨x,hx,same⟩
  obtain ⟨w,hw,diff⟩ := outside
  have away (j : Fin 6) : address root i ≠ address w j :=
    fun same => diff (SignedAttachments.address_injective same).1
  have distinct : shift (address w 0) ≠ shift (address w 1) := by
    intro same
    exact (by decide : (0 : Fin 6) ≠ 1)
      (SignedAttachments.address_injective (DenseCore.shift_injective same)).2
  exact (edge_iff ..).mpr
    ⟨⟨_,_,distinct,link_witness hu (address_occurs hw 0) (away 0),
      link_witness hu (address_occurs hw 1) (away 1)⟩,
      fun _ bad => (by decide : true ≠ false) (witness_hub_bit bad)⟩

private theorem propagated_dense {f : CNF Nat} (roots : DenseCore.HasTwoRoots f) {a : Mark}
    (active : a.1 ∈ (complete f).vars) {v : Nat} (used : v ∈ (complete f).vars) :
    (v,a.2) ∈ anchored (evidence (complete f),[a]) := by
  let p : Problem := (evidence (complete f),[a])
  have seed : Reach p.1 [a] (a.1,a.2) := Reach.start (by simp)
  have hub : Reach p.1 [a] (0,a.2) := by
    rcases DenseCore.variable_cases active with same | ⟨u,hu,same⟩
    · simpa only [same] using seed
    · have e := ParityReach.edge_step (dense_hub_edge roots hu) a.2
      exact Reach.step seed (by simpa only [Bool.xor_false,← same] using ParityReach.adjacent_symm e)
  apply (ParityReach.closure_exact (p := p) (fun z hz => ParityReach.anchor_live hz z.2) _).mpr
  rcases DenseCore.variable_cases used with rfl | ⟨u,hu,rfl⟩
  · exact hub
  · have e := ParityReach.edge_step (dense_hub_edge roots hu) a.2
    exact Reach.step hub (by simpa only [Bool.xor_false] using e)

set_option maxHeartbeats 650000 in
theorem dense_fixed {f : CNF Nat} (roots : DenseCore.HasTwoRoots f) :
    discover (complete f) = none := by
  let g := complete f
  let p := (g,evidence g)
  change (ParityReach.anchor p).bind (ParityReach.offer p) = none
  cases picked : ParityReach.anchor p with
  | none => rfl
  | some a =>
    have seed : a ∈ g.flatten := List.mem_of_find?_eq_some picked
    have tried : (ParityReach.offer p a).isSome = true :=
      List.find?_some (p := fun a => (ParityReach.offer p a).isSome) picked
    obtain ⟨q,hq,uses⟩ := List.mem_flatten.mp seed
    have active : a.1 ∈ g.vars := CNF.mem_vars.mpr ⟨q,hq,a.2,uses⟩
    let seen := anchored (p.2,[a])
    have reached (v : Nat) (hv : v ∈ g.vars) : (v,a.2) ∈ seen :=
      propagated_dense roots active hv
    obtain ⟨r,hr,negative,all⟩ := DenseCore.complete_monochromatic roots a.1 active (!a.2)
    have chosen : a.1 ∈ ParityReach.selected g seen := by
      apply List.mem_filter.mpr
      refine ⟨CNF.mem_distinctVars.mpr active,?_⟩
      have root := reached a.1 active
      obtain ⟨u,b⟩ := a
      cases b
      · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr root))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr root))
    change (ParityReach.finish g seen).isSome = true at tried
    unfold ParityReach.finish at tried
    split at tried
    · rename_i checked
      obtain ⟨single,valid⟩ := Bool.and_eq_true_iff.mp checked
      have consistent : ParityReach.conflict seen = false := by
        cases test : ParityReach.conflict seen
        · rfl
        · rw [test] at single
          contradiction
      obtain ⟨l,hl,_,yes⟩ := ParityReach.verified_autarky consistent valid r hr
        ⟨(a.1,!a.2),negative,List.mem_toFinset.mpr chosen⟩
      have inG : l.1 ∈ g.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
      have got := ParityReach.value_of_mem consistent (reached l.1 inG)
      have clash : a.2 = !a.2 := got.symm.trans (yes.trans (all l hl))
      have notEqual (b : Bool) : b ≠ !b := by cases b <;> decide
      exact (notEqual _ clash).elim
    · change false = true at tried
      contradiction

abbrev FixedInput := {f : ParityReach.FixedInput // discover f.1.1 = none}

def encFixed : FixedInput ↪ List Bool := (Function.Embedding.subtype _).trans ParityReach.encFixed

def reduce (f : CNF Nat) : FixedInput :=
  ⟨ParityReach.reduceFixed f,dense_fixed (DenseCore.normalized_roots f)⟩

theorem reduce_poly : ComputableInPolyTime reduce encCNF encFixed :=
  ParityReach.reduceFixed_poly.of_enc_eq (fun _ => rfl)

theorem P_eq_NP_of_fixed_solver (ask : FixedInput → Bool)
    (native : ComputableInPolyTime ask encFixed encBool)
    (correct : ∀ f, ask f = true ↔ f.1.1.1.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduce) (native.comp reduce_poly)
    (fun f => (correct (reduce f)).trans (DenseCore.reduce_correct f)) enc

end CanonicalResidual.TernaryPairEvidence

#print axioms CanonicalResidual.TernaryPairEvidence.dense_fixed
#print axioms CanonicalResidual.TernaryPairEvidence.P_eq_NP_of_fixed_solver
