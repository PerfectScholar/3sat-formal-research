import ResidualUnitBankAdaptiveSharedGateRelaxationClosureLinearPadding

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier.Padding

open Cslib.Logic.PL Finset DistinctSupports
open DenseLinearPadding (home localName)
open TwoTerminal (Names localRows mem_local specification)
open BinaryTorsoPath.TwoCut (Pins regions)

set_option maxHeartbeats 650000
set_option maxRecDepth 3600

private def positives : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,true),(8,true),(12,true)]]
private def negatives : CNF Nat := [[(1,false),(3,false),(5,false)],[(2,false),(7,false),(10,false)],[(4,false),(8,false),(11,false)]]

private theorem residue (v k : Nat) (small : k < 15) : localName v k % 16 = k := by
  unfold localName home
  omega

theorem positive_avoids (v seed : Nat) :
    ∃ r ∈ gadget v, ∀ l ∈ r,l.2 = true ∧ l.1 ≠ seed := by
  have checked : (List.range 16).all (fun k => positives.any (fun c =>
    c.all (fun l => decide (l.2 = true ∧ l.1 < 15 ∧ l.1 ≠ k)))) = true := by decide +kernel
  have part : positives ⊆ table := by decide +kernel
  have inside : seed % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨r,hr,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked _ inside)
  refine ⟨r.relabel (localName v),List.mem_map_of_mem (part hr),?_⟩
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨sign,small,apart⟩ := of_decide_eq_true (List.all_eq_true.mp test k hk)
  refine ⟨sign,fun collision => apart ?_⟩
  have eq := congrArg (· % 16) collision
  change localName v k.1 % 16 = seed % 16 at eq
  rwa [residue v k.1 small] at eq

theorem negative_avoids (v : Nat) (p : Pins) :
    ∃ r ∈ gadget v, ∀ l ∈ r,l.2 = false ∧ home v < l.1 ∧ l.1 ≠ p.1 ∧ l.1 ≠ p.2 := by
  have checked : (List.range 16).all (fun x => (List.range 16).all (fun y => negatives.any (fun c =>
    c.all (fun l => decide (l.2 = false ∧ 0 < l.1 ∧ l.1 < 15 ∧ l.1 ≠ x ∧ l.1 ≠ y))))) = true := by decide +kernel
  have part : negatives ⊆ table := by decide +kernel
  have lt (x : Nat) : x % 16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨r,hr,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked _ (lt p.1)) _ (lt p.2))
  refine ⟨r.relabel (localName v),List.mem_map_of_mem (part hr),?_⟩
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨sign,privateName,small,noLeft,noRight⟩ := of_decide_eq_true (List.all_eq_true.mp test k hk)
  have avoids (x : Nat) (away : k.1 ≠ x % 16) : localName v k.1 ≠ x := by
    intro same
    have eq := congrArg (· % 16) same
    rw [residue v k.1 small] at eq
    exact away eq
  exact ⟨sign,by show home v < home v + k.1; omega,avoids _ noLeft,avoids _ noRight⟩

private theorem one_unpinned {r : Clause Nat} (size : (support r).card = 3) (p : Pins) :
    ∃ l ∈ r,l.1 ≠ p.1 ∧ l.1 ≠ p.2 := by
  by_contra! none
  have limited : support r ⊆ ({p.1,p.2} : Finset Nat) := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
    by_cases left : l.1 = p.1
    · simp [left]
    · simp [none l hl left]
  have cap := (Finset.card_le_card limited).trans
    ((Finset.card_insert_le p.1 {p.2}).trans (by simp : ({p.2} : Finset Nat).card + 1 ≤ 2))
  omega

private theorem gadget_local {f : CNF Nat} (shape : HornPair.LinearThree f) {p : Pins} {s : Names}
    (area : s ∈ regions (pad f,p)) {v j : Nat} (seen : v ∈ f.distinctVars) (small : j < 15)
    (member : localName v j ∈ s) : gadget v ⊆ localRows (pad f) s := by
  have namesInArea (k : Nat) (hk : k < 15) (outside : localName v k ≠ p.1 ∧ localName v k ≠ p.2) :
      localName v k ∈ s := by
    by_cases same : k = j
    · simpa [same] using member
    · obtain ⟨r,hr,first,second⟩ := gadget_clique small hk (Ne.symm same)
      obtain ⟨x,hx,hxeq⟩ := support_mem.mp first
      obtain ⟨y,hy,hyeq⟩ := support_mem.mp second
      have rowLocal := mem_local.mpr ⟨gadget_subset seen hr,⟨x,hx,hxeq.symm ▸ member⟩⟩
      exact hyeq ▸ BinaryTorsoPath.TwoCut.region_closed area rowLocal hy (hyeq.symm ▸ outside)
  intro r hr
  have raw := gadget_subset seen hr
  obtain ⟨l,hl,off⟩ := one_unpinned ((pad_linear shape).1 r raw).2 p
  obtain ⟨k,hk,name⟩ := gadget_names hr (support_mem.mpr ⟨l,hl,rfl⟩)
  exact mem_local.mpr ⟨raw,l,hl,name.symm ▸ namesInArea k hk (name ▸ off)⟩

private theorem kept_by_restriction {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) (x : Nat) (b : Bool)
    (apart : ∀ l ∈ r,l.1 ≠ x) : r ∈ f.restrict x b := by
  apply CNF.mem_restrict.mpr
  refine ⟨r,hr,fun hl => apart (x,b) hl rfl,List.filter_eq_self.mpr ?_⟩
  intro l hl
  exact bne_iff_ne.mpr fun eq : l = (x,!b) => apart l hl (congrArg (fun q : Literal Nat => q.1) eq)

private theorem shares_neighbor {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f) {x y : Nat}
    (one : x ∈ support c) (two : y ∈ support c) : y ∈ NeutralPart.neighbors f x := by
  obtain ⟨a,ha,eqA⟩ := support_mem.mp one
  obtain ⟨b,hb,eqB⟩ := support_mem.mp two
  have localSeen : c ∈ localRows f [x] := mem_local.mpr ⟨hc,a,ha,by simp [eqA]⟩
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,localSeen,b.2,by cases b; cases eqB; exact hb⟩)

private theorem no_private_neighbor {f : CNF Nat} {s : Names} {seed v k : Nat}
    (outside : ¬ ∃ j < 15,seed = localName v j) (pos : 0 < k) (small : k < 15) :
    localName v k ∉ NeutralPart.neighbors (localRows (pad f) s) seed := by
  intro related
  obtain ⟨c,hc,bit,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp related)
  obtain ⟨part,x,hx,eq⟩ := mem_local.mp hc
  have raw := (mem_local.mp part).1
  have seen : localName v k ∈ support c := support_mem.mpr ⟨_,lit,rfl⟩
  have block := private_row raw pos small seen
  have names : seed ∈ support c := support_mem.mpr ⟨x,hx,by simpa using eq⟩
  exact outside (gadget_names block names)

private theorem blocked_at_zero {f : CNF Nat} {p : Pins} {s : Names} {v : Nat}
    (all : gadget v ⊆ localRows (pad f) s) :
    PairPart.witnesses (specification (pad f) p s false false)
      (PairPart.sampleBank (localRows (pad f) s) s) = false := by
  apply Bool.eq_false_iff.mpr
  intro held
  obtain ⟨cell,inBank,model⟩ := List.any_eq_true.mp held
  obtain ⟨seed,_,rfl⟩ := List.mem_map.mp inBank
  let body := localRows (pad f) s
  let g := NeutralPart.privateBit (NeutralPart.neighbors body seed) seed
  let a := Function.update (Function.update g p.2 false) p.1 false
  have whole : body.eval a = true := by
    change (specification (pad f) p s false false).eval g = true at model
    simpa only [specification,CNF.eval_restrict] using model
  by_cases near : ∃ j < 15,seed = localName v j
  · obtain ⟨j,hj,eq⟩ := near
    obtain ⟨c,hc,signs⟩ := positive_avoids v seed
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff a c).mp ((CNF.eval_eq_true_iff ..).mp whole c (all hc))
    have signs' := signs l hl
    have zero : a l.1 = false := by
      by_cases left : l.1 = p.1
      · simp [a,left]
      · by_cases right : l.1 = p.2
        · have off : p.2 ≠ p.1 := fun eq => left (right.trans eq)
          simp [a,right,off]
        · obtain ⟨k,hk,addr⟩ := gadget_names hc (support_mem.mpr ⟨l,hl,rfl⟩)
          have diff : j ≠ k := fun same => signs'.2 (by rw [addr,eq,same])
          obtain ⟨r,hr,inA,inB⟩ := gadget_clique hj hk diff
          have adjacent : l.1 ∈ NeutralPart.neighbors body seed :=
            shares_neighbor (all hr) (eq.symm ▸ inA) (addr.symm ▸ inB)
          simp [a,left,right,g,NeutralPart.privateBit,signs'.2,adjacent]
    simp [zero,signs'.1] at hit
  · obtain ⟨c,hc,signs⟩ := negative_avoids v p
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff a c).mp ((CNF.eval_eq_true_iff ..).mp whole c (all hc))
    obtain ⟨negative,privateName,left,right⟩ := signs l hl
    obtain ⟨k,hk,eq⟩ := gadget_names hc (support_mem.mpr ⟨l,hl,rfl⟩)
    have pos : 0 < k := by unfold localName at eq; omega
    have away := no_private_neighbor (f := f) (s := s) near pos hk
    have absent : l.1 ∉ NeutralPart.neighbors body seed := fun related => away (eq ▸ related)
    have one : a l.1 = true := by simp [a,left,right,g,NeutralPart.privateBit,absent]
    simp [one,negative] at hit

theorem pad_obstruction {f : CNF Nat} (shape : HornPair.LinearThree f) : BankObstruction (pad f) := by
  intro p _ s area
  obtain ⟨_,_,nonempty,active,_⟩ := PairPart.region_geometry area
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨v,seen,j,hj,eq⟩ := pad_names (CNF.mem_distinctVars.mp (active hw))
  have block := gadget_local shape area seen hj (eq ▸ hw)
  refine ⟨?_,blocked_at_zero block⟩
  obtain ⟨r,hr,signs⟩ := negative_avoids v p
  have clean := kept_by_restriction (kept_by_restriction (block hr) p.1 false (fun l h => (signs l h).2.2.1))
    p.2 false (fun l h => (signs l h).2.2.2)
  exact ⟨r,clean,by have width := ((pad_linear shape).1 r (gadget_subset seen hr)).1; omega⟩

theorem pad_fixed {f : CNF Nat} (shape : HornPair.LinearThree f) : RelaxationClosure.step (pad f) = pad f :=
  LinearBarrier.step_fixed (pad_linear shape) (pad_obstruction shape)

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.LinearBarrier.Padding
