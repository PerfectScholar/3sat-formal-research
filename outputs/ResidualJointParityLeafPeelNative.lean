import ResidualJointParityLeafPeel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn Equations encEqn)
open AffineAbsorption (State)
open TwoTerminal (outsideRows_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions regions_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev M := encPair G C
private abbrev N := encNat
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev B := encBool
private abbrev O := encOption B
private abbrev X := encPair M N
private abbrev Q := encPair X V
private abbrev P := encPair (encPair N V) G
private abbrev J := encOption P
private abbrev H := encPair M B

set_option maxHeartbeats 1500000

private theorem scaffold_poly : ComputableInPolyTime scaffold M C := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  have positive : ComputableInPolyTime (fun v : Nat => (v,true)) N L :=
    id'.prod (const (encOut := B) true)
  have row : ComputableInPolyTime rowSupport E R := (map positive).comp vars
  exact listAppend' (snd G C) ((map row).comp (fst G C))

private theorem names_poly : ComputableInPolyTime names M V :=
  (CNF.computableInPolyTime_distinctVars N).comp scaffold_poly

private theorem erased_poly : ComputableInPolyTime (fun p : State × Nat => erasedScaffold p.1 p.2) X C := by
  let Z := encPair X R
  let env := fst Z L
  let lit := snd Z L
  have row : ComputableInPolyTime (fun p : (State × Nat) × Clause Nat => p.2.filter (fun l => l.1 != p.1.2))
      Z R :=
    filterWithInput (test := fun (p : (State × Nat) × Clause Nat) l => l.1 != p.1.2)
      (snd X R) (bne lit.fst' env.fst'.snd')
  exact mapWithInput (f := fun (p : State × Nat) r => r.filter (fun l => l.1 != p.2))
    (scaffold_poly.comp (fst M N)) row

private theorem attaches_poly : ComputableInPolyTime (fun p : (State × Nat) × Scope => attaches p.1.1 p.1.2 p.2) Q B := by
  let old := fst X V
  let ns := snd X V
  let branch := local_state_poly.comp (old.fst'.prod ns)
  let present := (CNF.computableInPolyTime_vars N).comp (scaffold_poly.comp branch)
  exact contains present old.snd'

private theorem sides_poly : ComputableInPolyTime (fun p : State × Nat => sides p.1 p.2) X Vs := by
  have branches : ComputableInPolyTime
      (fun p : State × Nat => (regions (erasedScaffold p.1 p.2)).filter (attaches p.1 p.2)) X Vs :=
    filterWithInput (test := fun (p : State × Nat) ns => attaches p.1 p.2 ns)
      (regions_poly.comp erased_poly) attaches_poly
  have compare := unary_le' ((length_list N).comp (fst Q V).snd') ((length_list N).comp (snd Q V))
  exact mergeSortWithInput (r := fun (_ : State × Nat) (a b : Scope) => a.length ≤ b.length)
    branches compare (fun _ _ _ _ => Nat.le_trans) (fun _ a b => Nat.le_total a.length b.length)

private theorem pin_poly (b : Bool) : ComputableInPolyTime (fun p : State × Nat => pin p.1 p.2 b) X M := by
  let state := fst M N
  let row := encAffineEquation_mk_polyTime N (cons' (snd M N) (const [])) (const b)
  exact (cons' row state.fst').prod state.snd'

private theorem block_poly (k : Nat) : ComputableInPolyTime (solveBlock k) M O := by
  have direct : ComputableInPolyTime (BinaryPackets.solvePreparedPackets k) M O :=
    BinaryTorsoPath.Mixed.orElse_poly (BinaryPackets.solve_small_poly 6) (AffineRelativeBasis.solveBudget_poly k)
  exact BinaryTorsoPath.Mixed.orElse_poly direct (BinaryPackets.solve_compressed_poly k)

private theorem boundary_poly :
    ComputableInPolyTime (fun p : Nat × Bool × Bool => boundary p.1 p.2.1 p.2.2)
      (encPair N (encPair B B)) G := by
  let x := fst N (encPair B B)
  let flags := snd N (encPair B B)
  let unit (b : Bool) :=
    cons' (encAffineEquation_mk_polyTime N (cons' x (const [])) (const b)) (const (encOut := G) [])
  let yes := flags.snd'.ite (const (encOut := G) []) (unit false)
  let no := flags.snd'.ite (unit true) (const (encOut := G) [impossible])
  exact (flags.fst'.ite yes no).of_enc_eq (fun _ => rfl)

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun p : (State × Nat) × Scope => offer k p.1.1 p.1.2 p.2) Q J := by
  let q := fst X V
  let ns := snd X V
  let local_ := local_state_poly.comp (q.fst'.prod ns)
  let context := local_.prod q.snd'
  let U := encPair X (encPair N V)
  let prepare := context.prod (q.snd'.prod ns)
  let left := (block_poly k).comp ((pin_poly false).comp (fst X (encPair N V)))
  let right := (block_poly k).comp ((pin_poly true).comp (fst X (encPair N V)))
  let bodyInput := encPair U B
  let answer := fst bodyInput B
  let last := snd bodyInput B
  let key := answer.fst'.snd'
  let data := boundary_poly.comp (key.fst'.prod (answer.snd'.prod last))
  let formatted := key.prod data
  let test := right.comp (fst U B)
  let tail := optionMapWithInput (f := fun (p : ((State × Nat) × (Nat × Scope)) × Bool) b =>
    (p.1.2,boundary p.1.2.1 p.2 b)) test formatted
  let answerBoth := optionElimWithInput (body := fun (p : (State × Nat) × (Nat × Scope)) l =>
    (solveBlock k (pin p.1.1 p.1.2 true)).map fun r => (p.2,boundary p.2.1 l r))
    left (const (encOut := J) none) tail
  exact (answerBoth.comp prepare).of_enc_eq (fun p => by
    dsimp only [offer,Function.comp_apply]
    cases solveBlock k (pin (localState p.1.1 p.2) p.1.2 false) <;> rfl)

attribute [local irreducible] offer sides

private theorem around_poly (k : Nat) :
    ComputableInPolyTime (fun p : State × Nat => around k p.1 p.2) X J := by
  let keys := encPair X Vs
  let choices := snd X Vs
  have check : ComputableInPolyTime (fun p : ((State × Nat) × List Scope) × Scope =>
      offer k p.1.1.1 p.1.1.2 p.2) (encPair keys V) J :=
    (offer_poly k).comp ((fst keys V).fst'.prod (snd keys V))
  have scan : ComputableInPolyTime (fun p : (State × Nat) × List Scope => p.2.findSome? (offer k p.1.1 p.1.2))
      keys J :=
    findSome_poly (offer := fun (p : (State × Nat) × List Scope) ns => offer k p.1.1 p.1.2 ns) choices check
  let enough := unary_le' (const (encOut := encUnary) 2) ((length_list V).comp choices)
  let found := enough.ite scan (const (encOut := J) none)
  exact (found.comp ((id' (encIn := X)).prod sides_poly)).of_enc_eq (fun p => by
    by_cases h : 2 ≤ (sides p.1 p.2).length <;> simp [around,Function.comp_apply,h])

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) M J :=
  findSome_poly (offer := around k) names_poly (around_poly k)

theorem pick_exists_of_local_bound {k x : Nat} {s : State} {ns : Scope}
    (visible : x ∈ names s) (branches : 2 ≤ (sides s x).length) (listed : ns ∈ sides s x)
    (rows : (localState s ns).1.length + 1 ≤ k) (thin : ∀ r ∈ (localState s ns).2,r.length ≤ 2) :
    (pick k s).isSome = true := by
  have known (b : Bool) : (solveBlock k (pin (localState s ns) x b)).isSome = true :=
    solve_block_total rows thin
  obtain ⟨l,left⟩ := Option.isSome_iff_exists.mp (known false)
  obtain ⟨r,right⟩ := Option.isSome_iff_exists.mp (known true)
  have present : offer k s x ns = some ((x,ns),boundary x l r) := by
    simp [offer,left,right]
  have nonempty : around k s x ≠ none := by
    intro no
    have bad : (sides s x).findSome? (offer k s x) = none := by
      simpa only [around,branches,ite_true] using no
    have impossible := (List.findSome?_eq_none_iff.mp bad) ns listed
    rw [present] at impossible
    contradiction
  exact Option.isSome_iff_ne_none.mpr (fun no => nonempty ((List.findSome?_eq_none_iff.mp no) x visible))

private theorem retire_poly :
    ComputableInPolyTime (fun p : State × Scope => retire p.1 p.2) (encPair M V) M := by
  let D := encPair M V
  let state := fst M V
  let row := snd D E
  let context := fst (encPair D E) N
  let vars := encAffineEquation_vars_polyTime N row
  have touches : ComputableInPolyTime (fun p : (State × Scope) × Eqn => p.2.vars.any p.1.2.contains)
      (encPair D E) B := anyWithInput (test := fun (p : (State × Scope) × Eqn) v => p.1.2.contains v)
    vars (contains context.fst'.snd' (snd (encPair D E) N))
  have avoids : ComputableInPolyTime (fun p : (State × Scope) × Eqn => !(p.2.vars.any p.1.2.contains))
      (encPair D E) B := (bool_not.comp touches).of_enc_eq (fun _ => rfl)
  have aff : ComputableInPolyTime (fun p : State × Scope => p.1.1.filter (fun e => !(e.vars.any p.2.contains)))
      D G := filterWithInput (test := fun (p : State × Scope) e => !(e.vars.any p.2.contains)) state.fst' avoids
  let ordinary := outsideRows_poly.comp (state.snd'.prod (snd M V))
  exact aff.prod ordinary

private theorem replace_poly : ComputableInPolyTime (fun p : State × Packet => replace p.1 p.2) (encPair M P) M := by
  let fields := snd M P
  let kept := retire_poly.comp ((fst M P).prod fields.fst'.snd')
  exact (listAppend' kept.fst' fields.snd').prod kept.snd'

theorem tick_poly (k : Nat) : ComputableInPolyTime (tick k) H H := by
  let freeze := (id' (encIn := M)).prod (const (encOut := B) true)
  let progress := replace_poly.prod (const (encOut := B) false)
  let ask := optionElimWithInput (body := fun s p => (replace s p,false)) (pick_poly k) freeze progress
  exact ((snd M B).ite id' (ask.comp (fst M B))).of_enc_eq (fun _ => rfl)

private def growth (original : State) := 16 * (M original).length + 18

private theorem name_length {s : State} {v : Nat} (used : v ∈ names s) : (N v).length ≤ (M s).length := by
  rcases mem_names.mp used with ordinary | affine
  · obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp ordinary
    calc
      _ ≤ (L (v,b)).length := length_le_encPair_left N B (v,b)
      _ ≤ (R r).length := length_le_encList_of_mem L lit
      _ ≤ (C s.2).length := length_le_encList_of_mem R hr
      _ ≤ (M s).length := length_le_encPair_right G C s
  · obtain ⟨e,used,hv⟩ := XORSAT.mem_labels.mp affine
    calc
      _ ≤ (V e.vars).length := length_le_encList_of_mem N hv
      _ ≤ (E e).length := by
        rw [encAffineEquation_apply]
        exact length_le_encPair_left V B (e.vars,e.rhs)
      _ ≤ (G s.1).length := length_le_encList_of_mem E used
      _ ≤ (M s).length := length_le_encPair_left G C s

private theorem step_growth {k : Nat} {original s : State} (scope : names s ⊆ names original) :
    (M (step k s)).length ≤ (M s).length + growth original := by
  cases found : pick k s with
  | none =>
    simp only [step,found,Option.elim_none]
    exact Nat.le_add_right _ _
  | some p =>
    obtain ⟨x,live,ns,_,l,r,rfl,_,_⟩ := pick_exact found
    obtain ⟨count,rows⟩ := boundary_shape x l r
    have limit : (encNat x).length ≤ (M original).length := name_length (scope live)
    have bound (e : Eqn) (used : e ∈ boundary x l r) : (E e).length ≤ 4 * (M original).length + 4 := by
      have short : ((encList encNat) e.vars).length ≤ 2 * (M original).length + 1 := by
        rcases rows e used with empty | one
        · simp [empty,encList_nil]
        · rw [one,encList_cons,encList_nil,List.append_nil,length_frame]
          omega
      rw [encAffineEquation_apply,length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    have extra : (G (boundary x l r)).length ≤ 8 * (M original).length + 9 := by
      change ((encList E) (boundary x l r)).length ≤ _
      exact ((length_encList_le E (boundary x l r) bound).trans (Nat.mul_le_mul_right _ count)).trans (by omega)
    have oldAff : (G (retire s ns).1).length ≤ (G s.1).length :=
      length_encList_sublist E List.filter_sublist
    have oldCnf : (C (retire s ns).2).length ≤ (C s.2).length :=
      length_encList_sublist R List.filter_sublist
    rw [step,found,Option.elim_some]
    change (encPair G C ((retire s ns).1 ++ boundary x l r,(retire s ns).2)).length ≤ _
    have eq : (G ((retire s ns).1 ++ boundary x l r)).length =
        (G (retire s ns).1).length + (G (boundary x l r)).length := by
      change ((encList E) ((retire s ns).1 ++ boundary x l r)).length =
        ((encList E) (retire s ns).1).length + ((encList E) (boundary x l r)).length
      rw [encList_append,List.length_append]
    rw [length_encPair,length_encPair]
    simp only [eq,growth]
    omega

theorem close_poly (k : Nat) : ComputableInPolyTime (close k) M M := by
  let budget := (length_list N).comp names_poly
  let start : ComputableInPolyTime (fun s : State => (s,false)) M H :=
    id'.prod (const (encOut := B) false)
  have grows : PolyBounded (fun s : State => (M s).length) growth :=
    ((PolyBounded.const 16).mul .self).add (.const 18)
  have size : PolyBounded (fun s : State => (M s).length)
      (fun s => 2 * ((M s).length + (names s).length * growth s) + 2) :=
    ((PolyBounded.const 2).mul (PolyBounded.self.add (budget.polyBounded.mul grows))).add (.const 2)
  have compiled : ComputableInPolyTime (fun s : State => (tick k)^[(names s).length] (s,false)) M H :=
    (iterate_spec budget start (tick_poly k)
      (fun original i p => (p.2 = true → step k p.1 = p.1) ∧ names p.1 ⊆ names original ∧
        (M p.1).length ≤ (M original).length + i * growth original)
      (fun s => ⟨by simp,fun _ h => h,by simp⟩)
      (fun original i p _ inv => by
        obtain ⟨same,frozen⟩ := tick_refines k p inv.1
        refine ⟨frozen,?_⟩
        rw [same]
        refine ⟨fun v used => inv.2.1 ((step_names k p.1) used),?_⟩
        exact (step_growth inv.2.1).trans (by
          simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
            Nat.add_le_add_right inv.2.2 (growth original)))
      size
      (fun original i p hi inv => by
        change i ≤ (names original).length at hi
        have capped := inv.2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
        change (encPair M B p).length ≤ _
        rw [length_encPair]
        simp only [encBool_apply,List.length_singleton]
        omega)).1
  exact (fst M B).comp compiled

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) M O :=
  (solve_direct_poly k).comp ((close_poly k).comp BatchRepair.expose_poly)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.LeafPeel
