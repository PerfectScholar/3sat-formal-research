import ResidualCrossingCore
import ResidualInterfacePhaseExistence

/-! Complete phase selection can carry arbitrary 3-SAT on a single exposed partition. -/
namespace CanonicalResidual.CrossingCore

open Finset Cslib Cslib.Complexity Cslib.Logic.PL InterfaceSplit InterfaceRepairs GridBarrier

set_option maxHeartbeats 1000000

private def evenNames (f : Key) : Finset Nat := (vars f).filter fun v => v % 2 = 0

private theorem mem_evenNames (f : Key) (v : Nat) : v ∈ evenNames f ↔ v ∈ vars f ∧ v % 2 = 0 := Finset.mem_filter

private theorem packed {f : CNF Nat} {c : Clause Nat} (listed : c ∈ f)
    (positive : ∀ l ∈ c, l.2 = true) : c.toFinset ∈ encode f := by
  apply mem_encode.mpr
  refine ⟨⟨c,listed,rfl⟩,?_⟩
  rintro ⟨⟨v,s⟩,a,b⟩
  have first := positive _ (List.mem_toFinset.mp a)
  have last := positive _ (List.mem_toFinset.mp b)
  cases s <;> contradiction

private theorem leftAnchor_in (f : CNF Nat) : leftAnchor.toFinset ∈ encode (embed f) :=
  packed (List.mem_append_left _ (by simp)) (by decide)

private theorem rightAnchor_in (f : CNF Nat) : rightAnchor.toFinset ∈ encode (embed f) :=
  packed (List.mem_append_left _ (by simp)) (by decide)

private theorem name_source_even (v : Nat) : sourceName v % 2 = 0 := by unfold sourceName; omega
private theorem name_port_odd (v : Nat) : portName v % 2 = 1 := by unfold portName; omega
private theorem source_not_zero (v : Nat) : sourceName v ≠ 0 := by unfold sourceName; omega
private theorem port_not_zero (v : Nat) : portName v ≠ 0 := by unfold portName; omega

private theorem slot_mem {d : Clause Nat} (size : d.length = 3) {i : Nat} (small : i < 3) : slot d i ∈ d := by
  have here : i < d.length := by omega
  rw [slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem here,Option.getD_some]
  exact List.getElem_mem here

private theorem only_even {f : CNF Nat} (width : ∀ c ∈ f, c.length = 3) {c : Clause Nat} {l : Literal Nat}
    (item : c ∈ embed f) (used : l ∈ c) (even : l.1 % 2 = 0) :
    l.1 = 0 ∨ l.1 = 2 ∨ ∃ v ∈ f.distinctVars, sourceName v = l.1 := by
  have src (c : Clause Nat) (known : c ∈ f) (i : Nat) (small : i < 3) (eq : carry (slot c i) = l) :
      l.1 = 0 ∨ l.1 = 2 ∨ ∃ v ∈ f.distinctVars, sourceName v = l.1 := by
    have hit := slot_mem (width c known) small
    exact Or.inr (Or.inr ⟨(slot c i).1,CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨c,known,(slot c i).2,by exact hit⟩),congrArg Prod.fst eq⟩)
  rcases components item with rfl | rfl | ⟨v,hv,rfl⟩ | ⟨d,i,zip,rfl | rfl | rfl⟩
  · simp only [leftAnchor,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp
  · simp only [rightAnchor,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> contradiction
  · simp only [leftBus,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨v,hv,rfl⟩)
  · obtain ⟨hi,eq⟩ := List.mem_zipIdx' zip
    have known : d ∈ f := eq.symm ▸ List.getElem_mem hi
    simp only [crossFirst,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with ℓ | ℓ | rfl
    · exact src d known 0 (by decide) ℓ.symm
    · exact src d known 1 (by decide) ℓ.symm
    · change portName i % 2 = 0 at even
      rw [name_port_odd] at even
      exact ((by decide : (1 : Nat) ≠ 0) even).elim
  · obtain ⟨hi,eq⟩ := List.mem_zipIdx' zip
    have known : d ∈ f := eq.symm ▸ List.getElem_mem hi
    simp only [crossLast,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | ℓ
    · change portName i % 2 = 0 at even
      rw [name_port_odd] at even
      exact ((by decide : (1 : Nat) ≠ 0) even).elim
    · exact src d known 2 (by decide) ℓ.symm
  · simp only [rightBus,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · contradiction
    · contradiction
    · change portName i % 2 = 0 at even
      rw [name_port_odd] at even
      exact ((by decide : (1 : Nat) ≠ 0) even).elim

private theorem root_cone (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    cone (encode (embed f)) 0 2 true = evenNames (encode (embed f)) := by
  let k := encode (embed f)
  have l0 : 0 ∈ vars k := mem_vars.mpr ⟨_,leftAnchor_in f,true,by decide⟩
  have l2 : 2 ∈ vars k := mem_vars.mpr ⟨_,leftAnchor_in f,true,by decide⟩
  ext v
  constructor
  · intro inCone
    simp only [cone,Finset.mem_insert,Finset.mem_filter] at inCone
    rcases inCone with rfl | rfl | ⟨present,form⟩
    · exact (mem_evenNames k 0).mpr ⟨l0,by decide⟩
    · exact (mem_evenNames k 2).mpr ⟨l2,by decide⟩
    refine (mem_evenNames k v).mpr ⟨present,?_⟩
    obtain ⟨⟨c,hc,e⟩,_⟩ := mem_encode.mp form
    have zero : (0,true) ∈ c := List.mem_toFinset.mp (e.symm ▸ (by simp [Phase.busRow]))
    have third : (v,true) ∈ c := List.mem_toFinset.mp (e.symm ▸ (by simp [Phase.busRow]))
    rcases components hc with rfl | rfl | ⟨w,_,rfl⟩ | ⟨c,i,_,rfl | rfl | rfl⟩
    · simp [leftAnchor] at third
      rcases third with rfl | rfl <;> decide
    · simp [rightAnchor] at zero
    · simp [leftBus] at third
      rcases third with rfl | rfl | rfl
      · decide
      · decide
      · exact name_source_even _
    · simp [crossFirst,carry,source_not_zero,port_not_zero,Ne.symm] at zero
    · simp [crossLast,carry,source_not_zero,Ne.symm] at zero
    · simp [rightBus,port_not_zero,Ne.symm] at zero
  · intro inSide
    change v ∈ cone k 0 2 true
    simp only [cone,Finset.mem_insert,Finset.mem_filter]
    obtain ⟨live,even⟩ := (mem_evenNames k v).mp inSide
    obtain ⟨r,hr,s,hl⟩ := mem_vars.mp live
    obtain ⟨⟨c,hc,rfl⟩,_⟩ := mem_encode.mp hr
    rcases only_even width hc (List.mem_toFinset.mp hl) even with zero | two | ⟨w,hw,rfl⟩
    · exact Or.inl zero
    · exact Or.inr (Or.inl two)
    · have raw : leftBus w ∈ embed f := List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
      have signs : ∀ l ∈ leftBus w, l.2 = true := by simp [leftBus]
      have form : Phase.busRow 0 2 (sourceName w) true ∈ k := by
        simpa [leftBus,Phase.busRow] using packed raw signs
      exact Or.inr (Or.inr ⟨live,form⟩)

private theorem sides_easy (f : CNF Nat) :
    let k := encode (embed f)
    let L := evenNames k
    (∀ r ∈ localKey k L, (0,true) ∈ r) ∧
    ∀ r ∈ localKey k (vars k \ L), (1,true) ∈ r := by
  let k := encode (embed f)
  let L := evenNames k
  have cross (r : Row) (seen : r ∈ k) (l w : Literal Nat) (hl : l ∈ r) (hw : w ∈ r)
      (even : l.1 % 2 = 0) (odd : w.1 % 2 = 1) :
      ¬ Obligation.names r ⊆ L ∧ ¬ Obligation.names r ⊆ vars k \ L := by
    have evenL : l.1 ∈ L := (mem_evenNames k l.1).mpr ⟨mem_vars.mpr ⟨r,seen,l.2,hl⟩,even⟩
    have hasL : l.1 ∈ Obligation.names r := Obligation.mem_names.mpr ⟨l.2,hl⟩
    have hasR : w.1 ∈ Obligation.names r := Obligation.mem_names.mpr ⟨w.2,hw⟩
    refine ⟨?_,fun sub => (Finset.mem_sdiff.mp (sub hasL)).2 evenL⟩
    intro sub
    have impossible := ((mem_evenNames k w.1).mp (sub hasR)).2
    omega
  have classify (r : Row) (seen : r ∈ k) :
      (0,true) ∈ r ∨ (1,true) ∈ r ∨ (¬ Obligation.names r ⊆ L ∧ ¬ Obligation.names r ⊆ vars k \ L) := by
    obtain ⟨⟨c,hc,rfl⟩,_⟩ := mem_encode.mp seen
    rcases components hc with rfl | rfl | ⟨v,_,rfl⟩ | ⟨c,i,_,rfl | rfl | rfl⟩
    · exact Or.inl (by simp [leftAnchor])
    · exact Or.inr (Or.inl (by simp [rightAnchor]))
    · exact Or.inl (by simp [leftBus])
    · exact Or.inr (Or.inr (cross _ seen (carry (slot c 0)) (portName i,true) (by simp [crossFirst])
        (by simp [crossFirst]) (name_source_even _) (name_port_odd _)))
    · exact Or.inr (Or.inr (cross _ seen (carry (slot c 2)) (portName i,false) (by simp [crossLast])
        (by simp [crossLast]) (name_source_even _) (name_port_odd _)))
    · exact Or.inr (Or.inl (by simp [rightBus]))
  change (∀ r ∈ localKey k L, (0,true) ∈ r) ∧ ∀ r ∈ localKey k (vars k \ L), (1,true) ∈ r
  constructor
  · intro r found
    obtain ⟨seen,sub⟩ := Finset.mem_filter.mp found
    rcases classify r seen with first | last | mixed
    · exact first
    · have impossible : 1 % 2 = 0 := ((mem_evenNames k 1).mp (sub (Obligation.mem_names.mpr ⟨true,last⟩))).2
      contradiction
    · exact (mixed.1 sub).elim
  · intro r found
    obtain ⟨seen,sub⟩ := Finset.mem_filter.mp found
    rcases classify r seen with first | last | mixed
    · have zero : 0 ∈ L := (mem_evenNames k 0).mpr ⟨mem_vars.mpr ⟨r,seen,true,first⟩,by decide⟩
      exact ((Finset.mem_sdiff.mp (sub (Obligation.mem_names.mpr ⟨true,first⟩))).2 zero).elim
    · exact last
    · exact (mixed.2 sub).elim

private theorem sides_live (f : CNF Nat) :
    let k := encode (embed f)
    let L := evenNames k
    (vars (localKey k L)).Nonempty ∧ (vars (localKey k (vars k \ L))).Nonempty := by
  let k := encode (embed f)
  let L := evenNames k
  have existsL : leftAnchor.toFinset ∈ localKey k L := by
    refine Finset.mem_filter.mpr ⟨leftAnchor_in f,?_⟩
    intro v seen
    obtain ⟨s,hl⟩ := Obligation.mem_names.mp seen
    have name := mem_vars.mpr ⟨_,leftAnchor_in f,s,hl⟩
    simp only [leftAnchor,List.toFinset_cons,List.toFinset_nil,Finset.mem_insert,notMem_empty,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact (mem_evenNames k _).mpr ⟨name,by decide⟩
  have existsR : rightAnchor.toFinset ∈ localKey k (vars k \ L) := by
    refine Finset.mem_filter.mpr ⟨rightAnchor_in f,?_⟩
    intro v seen
    obtain ⟨s,hl⟩ := Obligation.mem_names.mp seen
    have name := mem_vars.mpr ⟨_,rightAnchor_in f,s,hl⟩
    simp only [rightAnchor,List.toFinset_cons,List.toFinset_nil,Finset.mem_insert,notMem_empty,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      exact Finset.mem_sdiff.mpr ⟨name,fun left => (by decide : _ ≠ 0) ((mem_evenNames k _).mp left).2⟩
  exact ⟨⟨0,mem_vars.mpr ⟨_,existsL,true,by decide⟩⟩,⟨1,mem_vars.mpr ⟨_,existsR,true,by decide⟩⟩⟩

def EasySides (f : CNF Nat) : Prop :=
  let k := encode f
  let L := cone k 0 2 true
  (∀ c ∈ f, c.length ≤ 3) ∧ (∀ r ∈ localKey k L, (0,true) ∈ r) ∧
    ∀ r ∈ localKey k (vars k \ L), (1,true) ∈ r

def PhaseSelection : Set (CNF Nat) := {f | EasySides f ∧ CompatiblePhases (encode f) (cone (encode f) 0 2 true)}

theorem native_phase_selection (f : CNF Nat) : native f ∈ PhaseSelection ↔ f ∈ ThreeSAT := by
  let g := SupportBlindReduction.reduceThreeSAT f
  let k := encode (embed g)
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have width : ∀ c ∈ g, c.length = 3 := fun c hc => (shape.1 c hc).1
  have geometry := root_cone g width
  have localEasy : EasySides (native f) := by
    unfold EasySides
    dsimp only
    change (∀ c ∈ embed g, c.length ≤ 3) ∧ (∀ r ∈ localKey k (cone k 0 2 true), (0,true) ∈ r) ∧
      ∀ r ∈ localKey k (vars k \ cone k 0 2 true), (1,true) ∈ r
    change cone k 0 2 true = evenNames k at geometry
    rw [geometry]
    exact ⟨embed_width g,sides_easy g⟩
  have phases : CompatiblePhases k (cone k 0 2 true) ↔ Sat k := by
    change cone k 0 2 true = evenNames k at geometry
    rw [geometry]
    exact compatible_iff_sat (sides_live g).1 (sides_live g).2
  change EasySides (native f) ∧ CompatiblePhases k (cone k 0 2 true) ↔ f ∈ ThreeSAT
  have solution : Sat k ↔ f ∈ ThreeSAT := (sat_encode (native f)).trans (native_sat f)
  exact ⟨fun x => solution.mp (phases.mp x.2),fun x => ⟨localEasy,phases.mpr (solution.mpr x)⟩⟩

theorem phaseSelection_npHard : NPHard encCNF PhaseSelection :=
  ThreeSAT_npHard.trans ⟨native,native_poly,fun f => (native_phase_selection f).symm⟩

end CanonicalResidual.CrossingCore

#print axioms CanonicalResidual.CrossingCore.native_phase_selection
#print axioms CanonicalResidual.CrossingCore.phaseSelection_npHard
