import ResidualColourNeighbourhoodBoundaryNAEAffineGuideBalancedSectionsEngine

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open ConditionedComponents (condition leaf)
open FourBoundary.Affine.Joint (localBoard localEqs mem_local_eq)
open PhaseJoin.AffineRows.PivotReduction (equations reduce_valid reduce_constants pivot_count)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection (projected_scope)

set_option maxRecDepth 22500
set_option maxHeartbeats 9000000
attribute [local irreducible] ComputableInPolyTime

abbrev N := encNat
abbrev B := encBool
abbrev K := encList N
abbrev L := encPair N B
abbrev R := encClause N
abbrev C := encCNF
abbrev G := XORSAT.encoding
abbrev E := encAffineEquation N
abbrev M := encPair G C
abbrev O := encOption B
abbrev Tok := encSum M (encSum O B)
abbrev Code := encList Tok

def nameBound (root : Board) : Nat :=
  root.2.distinctVars.length * (2 * (K root.2.distinctVars).length + 1)

def equationsBound (root : Board) : Nat :=
  root.2.distinctVars.length * (4 * nameBound root + 5)

def boardBound (root : Board) : Nat :=
  (M root).length + (2 * ((G (chart root.2)).length + equationsBound root) + 1 + (C root.2).length)

private theorem child_sublist {s : Board} {p : Lit} {b : Board} (used : b ∈ boards (compile s p)) :
    b.2.Sublist s.2 := by
  obtain ⟨h,_,rfl,_⟩ := compile_members used
  change (TwoTerminal.localRows (TwoTerminal.outsideRows s.2 [p.1]) h).Sublist s.2
  exact List.Sublist.trans List.filter_sublist List.filter_sublist

private theorem local_pivots_board (g : XORSAT.System) (h : List Nat) :
    PhaseJoin.AffineRows.Board (XORSAT.labels g)
      (localEqs (equations (PhaseJoin.AffineRows.PivotReduction.reduce g)) h) := by
  intro e used
  obtain ⟨listed,v,hv,_⟩ := mem_local_eq.mp used
  rcases List.mem_append.mp listed with main | tail
  · obtain ⟨p,atP,rfl⟩ := List.mem_map.mp main
    exact (reduce_valid g).chosen p atP
  · rw [reduce_constants g e tail] at hv
    simp at hv

private theorem local_pivots_count (g : XORSAT.System) (h : List Nat) :
    (localEqs (equations (PhaseJoin.AffineRows.PivotReduction.reduce g)) h).length ≤ (XORSAT.labels g).length := by
  let t := PhaseJoin.AffineRows.PivotReduction.reduce g
  have noConst : localEqs t.2 h = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e used
    obtain ⟨listed,v,hv,_⟩ := mem_local_eq.mp used
    rw [show e.vars = [] from reduce_constants g e listed] at hv
    exact List.not_mem_nil hv
  change ((t.1.map Prod.snd ++ t.2).filter (FourBoundary.Affine.Joint.eqTouches h)).length ≤ _
  rw [List.filter_append,show t.2.filter (FourBoundary.Affine.Joint.eqTouches h) = [] from noConst,
    List.append_nil]
  exact (List.length_filter_le ..).trans ((List.length_map _).le.trans (pivot_count (reduce_valid g)))

theorem child_board_size {root s b : Board} {p : Lit} (sub : s.2.Sublist root.2)
    (used : b ∈ boards (compile s p)) : (M b).length ≤ boardBound root := by
  have rawSub := (child_sublist used).trans sub
  obtain ⟨h,_,rfl,_⟩ := compile_members used
  let c := condition s p
  let g := (ReducedComponents.visible c).1
  have inclusion : XORSAT.labels g ⊆ root.2.distinctVars := by
    intro v seen
    obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp seen
    have atC : v ∈ c.2.distinctVars := projected_scope e he hv
    apply CNF.mem_distinctVars.mpr
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp atC)
    exact CNF.mem_vars.mpr ⟨r,sub.subset (TwoTerminal.mem_outside.mp hr).1,b,hl⟩
  have count := (XORSAT.nodup_labels g).length_le_of_subset inclusion
  have nameBits : (K (XORSAT.labels g)).length ≤ nameBound root := by
    exact (length_encList_le N _ (fun v hv => length_le_encList_of_mem N (inclusion hv))).trans
      (Nat.mul_le_mul_right _ count)
  let b := localBoard (ReducedComponents.board c) h
  have chartBits : (G (chart b.2)).length ≤ (G (chart root.2)).length :=
    length_encList_sublist E (rawSub.map rowEquation)
  have rawBits : (C b.2).length ≤ (C root.2).length := length_encList_sublist R rawSub
  have sparseBits := PhaseJoin.AffineRows.board_size (local_pivots_board g h)
  have sparse : (G b.1).length ≤ equationsBound root := by
    change (G (localEqs (equations (PhaseJoin.AffineRows.PivotReduction.reduce g)) h)).length ≤ equationsBound root
    exact sparseBits.trans (Nat.mul_le_mul
      ((local_pivots_count g h).trans count)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ nameBits) _))
  change (M (ResidualProduct.lift b)).length ≤ boardBound root
  rw [length_encPair]
  change 2 * (G (chart b.2 ++ b.1)).length + 1 + (C b.2).length ≤ _
  have joined : (G (chart b.2 ++ b.1)).length = (G (chart b.2)).length + (G b.1).length :=
    by change ((encList E) (chart b.2 ++ b.1)).length = _; rw [encList_append,List.length_append]; rfl
  rw [joined]
  unfold boardBound
  omega

private theorem children_in_code {side : Section} {b : Board}
    (used : ask b ∈ sectionCode side) : b ∈ boards side := by
  cases side with
  | none => simp [sectionCode,value,ask] at used
  | some bs =>
    simp only [sectionCode,List.mem_cons,ask,value,Sum.inl_ne_inr,false_or] at used
    obtain ⟨q,listed,part⟩ := List.mem_flatMap.mp used
    have eq : b = q := by simpa [ask,op] using part
    subst q
    exact listed

private theorem offer_children {k : Nat} {s b : Board} (used : ask b ∈ offer k s) :
    ∃ p : Lit, b ∈ boards (compile s p) := by
  cases h : leaf k s with
  | some t => simp [offer,h,ask,value] at used
  | none =>
    cases pick : choose s with
    | none => simp [offer,h,pick,ask,value] at used
    | some v =>
      simp only [offer,h,pick,cutCode,List.mem_append,List.mem_singleton,ask,op,Sum.inl_ne_inr,or_false]
        at used
      exact used.elim (fun h => ⟨(v,false),children_in_code h⟩) (fun h => ⟨(v,true),children_in_code h⟩)

theorem wave_shapes (k n : Nat) (root : Board) :
    ∀ b, ask b ∈ (expand k)^[n] [ask root] → b.2.Sublist root.2 ∧ (M b).length ≤ boardBound root := by
  induction n with
  | zero =>
    intro b used
    have eq : b = root := by simpa [ask] using used
    subst b
    exact ⟨List.Sublist.refl _,Nat.le_add_right ..⟩
  | succ n ih =>
    intro b used
    rw [Function.iterate_succ_apply'] at used
    obtain ⟨t,listed,child⟩ := List.mem_flatMap.mp used
    cases t with
    | inr t => simp [step,ask] at child
    | inl s =>
      obtain ⟨p,fromBoard⟩ := offer_children child
      have sub := (ih s listed).1
      exact ⟨(child_sublist fromBoard).trans sub,child_board_size sub fromBoard⟩

def codeBound (root : Board) : Nat := weight root * (2 * (boardBound root + 4) + 1)

theorem waves_bits (k n : Nat) (root : Board) :
    (Code ((expand k)^[n] [ask root])).length ≤ codeBound root := by
  let xs := (expand k)^[n] [ask root]
  have count : xs.length ≤ weight root :=
    (length_le_mass _).trans ((iterate_mass ..).trans_eq (by simp [mass,ask,tokenWeight]))
  have bits (t : Token) (used : t ∈ xs) : (Tok t).length ≤ boardBound root + 4 := by
    rcases t with b | (v | op)
    · have cap := (wave_shapes k n root b used).2
      simp only [encSum_inl,List.length_cons]
      omega
    · rcases v with _ | b
      · change 2 ≤ boardBound root + 4
        omega
      · change 4 ≤ boardBound root + 4
        omega
    · change 3 ≤ boardBound root + 4
      omega
  exact (length_encList_le Tok xs bits).trans (Nat.mul_le_mul_right _ count)

#print axioms child_board_size
#print axioms wave_shapes
#print axioms waves_bits

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
