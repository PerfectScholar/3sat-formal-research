import ResidualContextGroundSeparatorPairRelaxation
import ResidualContextGroundSeparatorPairControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Control

open Cslib.Logic.PL Cslib.Complexity PhaseJoin BinaryTorsoPath
open AffineClauseVolume (Satisfiable)
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
attribute [local irreducible] Raw.decode Factor.ask Factor.collect Factor.ground Split.narrowAnswer Split.branch
  Saturation.attempt Pair.packets Pair.pieces Pair.side Relaxation.side Relaxation.refutes

private theorem wide_stops_binary_entries {s : Mixed} {rank cap held width : Nat}
    (wide : ¬ ProjectedPins.Binary s.2) :
    Split.narrowAnswer s = none ∧ Saturation.attempt rank cap held width s = none := by
  have first : Split.narrowAnswer s = none := by
    cases h : Split.narrowAnswer s with
    | none => rfl
    | some b =>
      have shape := (Split.narrow_recognizes s).mp (by rw [h]; rfl)
      exact (wide shape.2).elim
  have fails : s.2.all AffineBinaryAbsorption.binary ≠ true := fun h =>
    wide (fun r used => of_decide_eq_true (List.all_eq_true.mp h r used))
  exact ⟨first,by rw [Saturation.attempt,Tables.collect,ite_eq_right fails,Option.bind_none]⟩

private theorem restrict_keeps {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (pins : Clause Nat)
    (away : ∀ l ∈ r,∀ p ∈ pins,l.1 ≠ p.1) : r ∈ f.restrictList pins := by
  induction pins generalizing f with
  | nil => exact used
  | cons p ps ih =>
    apply ih _ (fun l hl c hc => away l hl c (List.mem_cons_of_mem _ hc))
    apply CNF.mem_restrict.mpr
    refine ⟨r,used,(fun h => away p h p List.mem_cons_self rfl),?_⟩
    apply List.filter_eq_self.mpr
    intro l hl
    exact decide_eq_true (fun eq => by
      have same := congrArg (fun x : Lit => x.1) eq
      exact away l hl p List.mem_cons_self same)

private theorem rewrite_keeps {s : Mixed} {r : Clause Nat} (used : r ∈ s.2) (pins : Clause Nat)
    (away : ∀ l ∈ r,∀ p ∈ pins,l.1 ≠ p.1) : r ∈ (ContextGround.rewrite s pins).2 := by
  apply List.mem_append_right
  exact restrict_keeps used pins away

private theorem iterate_keeps_external {s : Mixed} {r : Clause Nat} (used : r ∈ s.2)
    (away : ∀ l ∈ r,l.1 ∉ XORSAT.labels s.1) (k : Nat) : r ∈ ((Fixed.step^[k]) s).2 := by
  induction k generalizing s with
  | zero => exact used
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih ?_ (fun l hl h => away l hl (Fixed.step_labels_subset s h))
    rw [Fixed.step,Fixed.advance]
    split
    · exact used
    · exact rewrite_keeps used _ (fun l hl p hp same => away l hl (same.symm ▸ ((ContextGround.plan_exact s p).mp hp).1))

theorem old_ask_declines_with_two_external_rows {rank cap held width : Nat} {s : Mixed} {r t : Clause Nat}
    (hasR : r ∈ s.2) (hasT : t ∈ s.2) (largeR : 2 < r.length) (largeT : 2 < t.length)
    (externalR : ∀ l ∈ r,l.1 ∉ XORSAT.labels s.1) (externalT : ∀ l ∈ t,l.1 ∉ XORSAT.labels s.1)
    (spread : ∀ v : Nat,(∀ l ∈ r,l.1 ≠ v) ∨ (∀ l ∈ t,l.1 ≠ v)) :
    Factor.ask rank cap held width s = none := by
  have miss {c : Clause Nat} (hc : c ∈ s.2) (large : 2 < c.length)
      (external : ∀ l ∈ c,l.1 ∉ XORSAT.labels s.1) {v : Nat} (away : ∀ l ∈ c,l.1 ≠ v) (bit : Bool) :
      Split.branch rank cap held width s (v,bit) = none := by
    let p := ContextGround.rewrite s [(v,bit)]
    have still : c ∈ p.2 := rewrite_keeps hc _ (fun l hl x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact away l hl)
    have onOutside : ∀ l ∈ c,l.1 ∉ XORSAT.labels p.1 :=
      fun l hl live => external l hl (Fixed.labels_after_rewrite.mp live).1
    have remains : c ∈ (Fixed.close p).2 := iterate_keeps_external still onOutside _
    have bad : ¬ ProjectedPins.Binary (Fixed.close p).2 := fun thin => (Nat.not_le_of_gt large) (thin c remains)
    have ⟨n,g⟩ := wide_stops_binary_entries (rank := rank) (cap := cap) (held := held) (width := width) bad
    rw [Split.branch,Split.conditioned]
    change Split.onBranch rank cap held width (Fixed.close p) = none
    rw [Split.onBranch,n,Option.orElse_none,g]
  have ⟨n,g⟩ := wide_stops_binary_entries (rank := rank) (cap := cap) (held := held) (width := width)
    (fun thin => Nat.not_le_of_gt largeR (thin r hasR))
  rw [Factor.ask,n,Option.orElse_none,Split.onPrepared,g,Option.orElse_none,Split.scan,List.findSome?_eq_none_iff]
  intro v _
  have both (bit : Bool) : Split.branch rank cap held width s (v,bit) = none :=
    (spread v).elim (fun h => miss hasR largeR externalR h bit) (fun h => miss hasT largeT externalT h bit)
  rw [Split.try_at_pair,both false,both true]
  rfl

def leftWide : Clause Nat := [(6,true),(7,true),(8,true)]
def rightWide : Clause Nat := [(9,true),(10,true),(11,true)]

def frame : CNF Nat := Pair.Control.wires ++ [leftWide,rightWide,[(2,true),(6,true)],[(3,false),(9,true)]]

def padded (flip : Bool) : Mixed := ((Pair.Control.source flip).1,frame)

def formula (flip : Bool) : CNF Nat :=
  AffineScopedImage.reify [Pair.Control.firstGate,Pair.Control.secondGate flip] frame

def query (flip : Bool) : Pair.Query := (padded flip,(0,1))

private def center (flip : Bool) (b : Pair.Bits) : Mixed := ([⟨[2,3],b.1⟩,⟨[4,5],flip + b.2⟩],frame)

private def easyParts (b : Pair.Bits) : List Mixed := [([],[]),([],[[(0,b.1)]]),([],[[(1,b.2)]])]

private def selectedParts (flip : Bool) (b : Pair.Bits) : List Mixed := Pair.pieces (0,1) (Pair.packets (query flip)) b

theorem raw_width (flip : Bool) : ∀ c ∈ formula flip,c.length ≤ 3 := by
  have h : (formula flip).all (fun c => Decidable.decide (c.length ≤ 3)) = true := by cases flip <;> decide +kernel
  exact fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

theorem raw_decode (flip : Bool) : Raw.decode (formula flip) = padded flip := by
  cases flip <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem center_used (flip : Bool) (b : Pair.Bits) : center flip b ∈ selectedParts flip b := by
  rcases b with ⟨x,y⟩
  cases flip <;> cases x <;> cases y <;> decide +kernel

private theorem parts_covered (flip : Bool) (b : Pair.Bits) (p : Mixed) (used : p ∈ selectedParts flip b) :
    p = center flip b ∨ p ∈ easyParts b := by
  have contents : (selectedParts flip b).all (fun p => (p == center flip b) || (easyParts b).contains p) = true := by
    rcases b with ⟨x,y⟩
    cases flip <;> cases x <;> cases y <;> decide +kernel
  simpa only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] using List.all_eq_true.mp contents p used

private theorem easy_sat (b : Pair.Bits) (p : Mixed) (used : p ∈ easyParts b) : Satisfiable p := by
  simp only [easyParts,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨fun _ => false,fun _ h => (List.not_mem_nil h).elim,rfl⟩
  · exact ⟨fun _ => b.1,fun _ h => (List.not_mem_nil h).elim,by cases b.1 <;> rfl⟩
  · exact ⟨fun _ => b.2,fun _ h => (List.not_mem_nil h).elim,by cases b.2 <;> rfl⟩

private theorem far_apart (v : Nat) : (∀ l ∈ leftWide,l.1 ≠ v) ∨ (∀ l ∈ rightWide,l.1 ≠ v) := by
  by_cases onLeft : v = 6 ∨ v = 7 ∨ v = 8
  · right
    intro l hl
    simp only [rightWide,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases onLeft with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> decide
  · left
    intro l hl eq
    simp only [leftWide,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h | h | h
    · exact onLeft (.inl (eq.symm.trans (congrArg Prod.fst h)))
    · exact onLeft (.inr (.inl (eq.symm.trans (congrArg Prod.fst h))))
    · exact onLeft (.inr (.inr (eq.symm.trans (congrArg Prod.fst h))))

private theorem dark_center (rank cap held width : Nat) (flip : Bool) (b : Pair.Bits) :
    Factor.ask rank cap held width (center flip b) = none := by
  refine old_ask_declines_with_two_external_rows (r := leftWide) (t := rightWide)
    (by simp [center,frame]) (by simp [center,frame]) (by decide) (by decide) ?_ ?_ far_apart
  · intro l hl
    simp only [leftWide,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases b with ⟨x,y⟩
    rcases hl with rfl | rfl | rfl <;> cases flip <;> cases x <;> cases y <;> decide +kernel
  · intro l hl
    simp only [rightWide,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases b with ⟨x,y⟩
    rcases hl with rfl | rfl | rfl <;> cases flip <;> cases x <;> cases y <;> decide +kernel

theorem old_pair_declines (rank cap held width : Nat) (flip : Bool) (b : Pair.Bits) :
    Pair.side rank cap held width (0,1) (Pair.packets (query flip)) b = none := by
  rw [Pair.side]
  change Factor.collect rank cap held width (selectedParts flip b) = none
  cases hit : Factor.collect rank cap held width (selectedParts flip b) with
  | none => rfl
  | some answer =>
    cases answer
    · obtain ⟨p,used,bad⟩ := (Factor.collect_false ..).mp hit
      rcases parts_covered flip b p used with rfl | easy
      · rw [dark_center] at bad
        cases bad
      · exact (Bool.false_ne_true ((Factor.ask_exact bad).mpr (easy_sat b p easy))).elim
    · have atCenter := (Factor.collect_true ..).mp hit _ (center_used flip b)
      rw [dark_center] at atCenter
      cases atCenter

private theorem wires_in_binary (flip : Bool) (b : Pair.Bits) : Pair.Control.wires ⊆ binaryFrame (center flip b) := by
  have listed : Pair.Control.wires.all (binaryFrame (center flip b)).contains = true := by
    change Pair.Control.wires.all (frame.filter AffineBinaryAbsorption.binary).contains = true
    decide +kernel
  exact fun r hr => List.contains_iff_mem.mp (List.all_eq_true.mp listed r hr)

private theorem center_inconsistent (flip : Bool) (b : Pair.Bits) (denied : (b.1 ^^ b.2) ≠ flip) :
    ¬ Satisfiable ((center flip b).1,binaryFrame (center flip b)) := by
  rintro ⟨a,board,clauses⟩
  let lifted (v : Nat) := if v = 0 then b.1 else if v = 1 then b.2 else a v
  have eqs : (Pair.Control.source flip).1.Holds lifted := by
    intro e he
    simp only [Pair.Control.source,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · have eq := board ⟨[2,3],b.1⟩ List.mem_cons_self
      change a 2 + (a 3 + 0) = b.1 at eq
      change b.1 + (a 2 + (a 3 + 0)) = false
      rw [eq]
      cases b.1 <;> rfl
    · have eq := board ⟨[4,5],flip + b.2⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
      change a 4 + (a 5 + 0) = flip + b.2 at eq
      change b.2 + (a 4 + (a 5 + 0)) = flip
      rw [eq]
      cases b.2 <;> cases flip <;> rfl
  have w : Pair.Control.wires.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp clauses r (wires_in_binary flip b hr)
  have excludes : Pair.Control.wires.vars.all (fun v => v != 0 && v != 1) = true := by decide +kernel
  have same : Pair.Control.wires.eval lifted = Pair.Control.wires.eval a := by
    apply CNF.eval_congr
    intro v hv
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp excludes v hv)
    have left : v ≠ 0 := bne_iff_ne.mp h.1
    have right : v ≠ 1 := bne_iff_ne.mp h.2
    simp [lifted,left,right]
  have model : Pair.Admits (Pair.Control.query flip) b := ⟨lifted,⟨eqs,same.trans w⟩,rfl,rfl⟩
  exact denied ((Pair.Control.joint_relation flip b).mp model)

private theorem center_rejected (flip : Bool) (b : Pair.Bits) (denied : (b.1 ^^ b.2) ≠ flip) :
    refutes (center flip b) = true := by
  apply refutes_of_narrow_inconsistent _ (center_inconsistent flip b denied)
  intro e he
  simp only [center,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> exact le_rfl

theorem new_pair_refutes (rank cap held width : Nat) (flip : Bool) (b : Pair.Bits) (denied : (b.1 ^^ b.2) ≠ flip) :
    side rank cap held width (0,1) (Pair.packets (query flip)) b = some false :=
  side_refutes (center_used flip b) (center_rejected flip b denied)

private theorem padded_positive : Pair.Admits (query true) (false,true) := by
  let a := ([1,6,7,8,9,10,11] : Names).contains
  refine ⟨a,⟨?_,by decide +kernel⟩,rfl,rfl⟩
  intro e he
  simp only [query,padded,Pair.Control.source,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> rfl

theorem compatible_pair_stays_unknown (rank cap held width : Nat) :
    side rank cap held width (0,1) (Pair.packets (query true)) (false,true) = none := by
  have possible := (Pair.pieces_exact (query true) (false,true)).mp padded_positive
  have no : (selectedParts true (false,true)).any refutes = false := by
    apply List.any_eq_false.mpr
    intro p hp
    exact fun h => refutes_sound h (possible p hp)
  rw [Relaxation.side,collect]
  change (if (selectedParts true (false,true)).any refutes then some false else
    Factor.collect rank cap held width (selectedParts true (false,true))) = none
  have old := old_pair_declines rank cap held width true (false,true)
  rw [Pair.side] at old
  simp only [no,Bool.false_eq_true,ite_false]
  exact old

theorem new_raw_denial (rank cap held width : Nat) (flip : Bool) (b : Pair.Bits) (denied : (b.1 ^^ b.2) ≠ flip) :
    Pair.deny (0,1) b ∈ (enrich rank cap held width (Raw.decode (formula flip))).2 := by
  rw [raw_decode,enrich]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨(0,1),by cases flip <;> decide +kernel,?_⟩
  change Pair.deny (0,1) b ∈ observe rank cap held width (query flip)
  apply List.mem_map.mpr
  refine ⟨b,List.mem_filter.mpr ⟨TwoTerminal.bits_complete ..,?_⟩,rfl⟩
  rw [profile,TwoCut.value_tabulate]
  change (side rank cap held width (0,1) (Pair.packets (query flip)) b == some false) = true
  rw [new_pair_refutes rank cap held width flip b denied]
  rfl

theorem raw_signed_rows_learned (rank cap held width : Nat) (flip : Bool) :
    Pair.Control.wanted flip ⊆ (enrich rank cap held width (Raw.decode (formula flip))).2 := by
  cases flip <;> intro r hr <;>
    simp only [Pair.Control.wanted,Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hr
  · rcases hr with rfl | rfl
    · exact new_raw_denial rank cap held width false (false,true) (by decide)
    · exact new_raw_denial rank cap held width false (true,false) (by decide)
  · rcases hr with rfl | rfl
    · exact new_raw_denial rank cap held width true (false,false) (by decide)
    · exact new_raw_denial rank cap held width true (true,true) (by decide)

private def affineConflict : Mixed :=
  ([AffineCertificate.equation (0,1,2,false),AffineCertificate.equation (0,1,2,true)],
    [leftWide,rightWide,[(0,true),(6,true)],[(0,false),(9,true)]])

theorem full_affine_check_needed : TwoSAT.solve (binaryQuery affineConflict) = true ∧ refutes affineConflict = true := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair.Relaxation.Control
