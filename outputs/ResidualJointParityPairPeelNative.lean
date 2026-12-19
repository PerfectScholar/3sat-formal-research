import ResidualJointParityPairPeel

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn encEqn)
open AffineAbsorption (State)
open LeafPeel (names mem_names retire)
open TwoTerminal (outsideRows_poly)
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
private abbrev Reply := encPair O O
private abbrev Profile := encPair Reply Reply
private abbrev F := encPair N N
private abbrev X := encPair M F
private abbrev Q := encPair X V
private abbrev P := encPair V C
private abbrev J := encOption P
private abbrev H := encPair M B

set_option maxHeartbeats 1700000

private theorem scaffold_poly : ComputableInPolyTime scaffold M C := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  have positive : ComputableInPolyTime (fun v : Nat => (v,true)) N L :=
    id'.prod (const (encOut := B) true)
  have row : ComputableInPolyTime rowSupport E R := (map positive).comp vars
  exact listAppend' (snd G C) ((map row).comp (fst G C))

private theorem names_poly : ComputableInPolyTime names M V :=
  (CNF.computableInPolyTime_distinctVars N).comp scaffold_poly

private theorem sides_poly : ComputableInPolyTime (fun q : State × Pins => sides q.1 q.2) X Vs := by
  let ns := snd X V
  let port := (fst X V).snd'
  let context := (fst X V).fst'.prod ns
  let used := (CNF.computableInPolyTime_vars N).comp (scaffold_poly.comp (local_state_poly.comp context))
  have attached : ComputableInPolyTime (fun q : (State × Pins) × Scope => joinsBoth q.1.1 q.1.2 q.2) Q B :=
    bool_and' (contains used port.fst') (contains used port.snd')
  let catalog := BinaryTorsoPath.TwoCut.regions_poly.comp ((scaffold_poly.comp (fst M F)).prod (snd M F))
  have branches : ComputableInPolyTime
      (fun q : State × Pins => (BinaryTorsoPath.TwoCut.regions (cut q.1 q.2)).filter (joinsBoth q.1 q.2)) X Vs :=
    filterWithInput (test := fun (q : State × Pins) ns => joinsBoth q.1 q.2 ns) catalog attached
  have compare := unary_le' ((length_list N).comp (fst Q V).snd') ((length_list N).comp (snd Q V))
  exact mergeSortWithInput (r := fun (_ : State × Pins) (a b : Scope) => a.length ≤ b.length)
    branches compare (fun _ _ _ _ => Nat.le_trans) (fun _ a b => Nat.le_total a.length b.length)

private theorem pin_poly (b : Bits) : ComputableInPolyTime (fun q : State × Pins => pin q.1 q.2 b) X M := by
  let p := snd M F
  let r1 := cons' (p.fst'.prod (const (encOut := B) b.1)) (const (encOut := R) [])
  let r2 := cons' (p.snd'.prod (const (encOut := B) b.2)) (const (encOut := R) [])
  exact (fst M F).fst'.prod (cons' r1 (cons' r2 (fst M F).snd'))

private theorem block_poly (k : Nat) : ComputableInPolyTime (solveBlock k) M O := by
  have direct : ComputableInPolyTime (BinaryPackets.solvePreparedPackets k) M O :=
    BinaryTorsoPath.Mixed.orElse_poly (BinaryPackets.solve_small_poly 6) (AffineRelativeBasis.solveBudget_poly k)
  exact BinaryTorsoPath.Mixed.orElse_poly direct (BinaryPackets.solve_compressed_poly k)

private theorem profile_poly (k : Nat) :
    ComputableInPolyTime (fun q : State × Pins => profile k q.1 q.2) X Profile := by
  let cell (b : Bits) := (block_poly k).comp (pin_poly b)
  exact ((cell (false,false)).prod (cell (false,true))).prod
    ((cell (true,false)).prod (cell (true,true)))

private theorem complete_poly : ComputableInPolyTime complete Profile B := by
  let left := fst Reply Reply
  let right := snd Reply Reply
  have c := bool_and' (optionIsSome left.fst') (bool_and' (optionIsSome left.snd')
    (bool_and' (optionIsSome right.fst') (optionIsSome right.snd')))
  exact c.of_enc_eq (fun q => by simp [complete,TwoTerminal.bits,BinaryTorsoPath.TwoCut.valueAt])

attribute [local irreducible] sides profile complete in
private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun q : (State × Pins) × Scope => offer k q.1.1 q.1.2 q.2) Q J := by
  let q := fst X V
  let ns := snd X V
  let local_ := local_state_poly.comp (q.fst'.prod ns)
  let T := encPair (encPair F V) Profile
  let prepare := (q.snd'.prod ns).prod ((profile_poly k).comp (local_.prod q.snd'))
  let key := fst (encPair F V) Profile
  let table := snd (encPair F V) Profile
  let summary := CutReports.emit_poly.comp (key.fst'.prod table)
  have accepted : ComputableInPolyTime (fun q : (Pins × Scope) × BinaryTorsoPath.TwoCut.Profile =>
      if complete q.2 then some (q.1.2,CutReports.emit q.1.1 q.2) else none) T J :=
    ((complete_poly.comp table).ite ((optionSome P).comp (key.snd'.prod summary)) (const (encOut := J) none))
  exact (accepted.comp prepare).of_enc_eq (fun _ => rfl)

attribute [local irreducible] sides offer in
private theorem around_poly (k : Nat) :
    ComputableInPolyTime (fun q : State × Pins => around k q.1 q.2) X J := by
  let keys := encPair X Vs
  let choices := snd X Vs
  have check : ComputableInPolyTime (fun q : ((State × Pins) × List Scope) × Scope =>
      offer k q.1.1.1 q.1.1.2 q.2) (encPair keys V) J :=
    (offer_poly k).comp ((fst keys V).fst'.prod (snd keys V))
  have scan : ComputableInPolyTime (fun q : (State × Pins) × List Scope => q.2.findSome? (offer k q.1.1 q.1.2))
      keys J := findSome_poly (offer := fun (q : (State × Pins) × List Scope) ns => offer k q.1.1 q.1.2 ns) choices check
  let enough := unary_le' (const (encOut := encUnary) 2) ((length_list V).comp choices)
  exact ((enough.ite scan (const (encOut := J) none)).comp ((id' (encIn := X)).prod sides_poly)).of_enc_eq
    (fun q => by by_cases h : 2 ≤ (sides q.1 q.2).length <;> simp [around,Function.comp_apply,h])

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) M J :=
  findSome_poly (offer := around k) (CutReports.ordered_pairs_poly.comp names_poly) (around_poly k)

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

private theorem replace_poly : ComputableInPolyTime (fun q : State × Packet => replace q.1 q.2) (encPair M P) M := by
  let fields := snd M P
  let kept := retire_poly.comp ((fst M P).prod fields.fst')
  exact kept.fst'.prod (listAppend' kept.snd' fields.snd')

theorem tick_poly (k : Nat) : ComputableInPolyTime (tick k) H H := by
  let freeze := (id' (encIn := M)).prod (const (encOut := B) true)
  let progress := replace_poly.prod (const (encOut := B) false)
  let ask := optionElimWithInput (body := fun s p => (replace s p,false)) (pick_poly k) freeze progress
  exact ((snd M B).ite id' (ask.comp (fst M B))).of_enc_eq (fun _ => rfl)

private def growth (original : State) := 128 * (M original).length + 168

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
  | some packet =>
    obtain ⟨p,valid,ns,_,_,rfl⟩ := pick_exact found
    obtain ⟨left,right,_⟩ := CutReports.ordered_mem.mp valid
    let q := profile k (localState s ns) p
    obtain ⟨count,shape⟩ := summary_shape p q
    have maxLeft := name_length (scope left)
    have maxRight := name_length (scope right)
    have bound (r : Clause Nat) (used : r ∈ CutReports.emit p q) : (R r).length ≤ 8 * (M original).length + 10 := by
      obtain ⟨width,labels⟩ := shape r used
      have lit (l : Literal Nat) (used : l ∈ r) : (L l).length ≤ 2 * (M original).length + 2 := by
        have n : (N l.1).length ≤ (M original).length := (labels l used).elim
          (fun eq => eq ▸ maxLeft) (fun eq => eq ▸ maxRight)
        change (encPair N B l).length ≤ _
        rw [length_encPair]
        simp only [encBool_apply,List.length_singleton]
        omega
      change ((encList L) r).length ≤ _
      exact (length_encList_le L r lit).trans (by rw [width]; omega)
    have extra : (C (CutReports.emit p q)).length ≤ 64 * (M original).length + 84 := by
      change ((encList R) (CutReports.emit p q)).length ≤ _
      exact ((length_encList_le R (CutReports.emit p q) bound).trans
        (Nat.mul_le_mul_right _ count)).trans (by omega)
    have oldAff : (G (retire s ns).1).length ≤ (G s.1).length := length_encList_sublist E List.filter_sublist
    have oldCnf : (C (retire s ns).2).length ≤ (C s.2).length := length_encList_sublist R List.filter_sublist
    rw [step,found,Option.elim_some]
    change (encPair G C ((retire s ns).1,(retire s ns).2 ++ CutReports.emit p q)).length ≤ _
    have eq : (C ((retire s ns).2 ++ CutReports.emit p q)).length =
        (C (retire s ns).2).length + (C (CutReports.emit p q)).length := by
      change ((encList R) ((retire s ns).2 ++ CutReports.emit p q)).length =
        ((encList R) (retire s ns).2).length + ((encList R) (CutReports.emit p q)).length
      rw [encList_append,List.length_append]
    rw [length_encPair,length_encPair]
    simp only [eq,growth]
    omega

private theorem repeat_poly (k : Nat) (move : State × Bool → State × Bool)
    (machine : ComputableInPolyTime move H H)
    (moves : ∀ p, (move p).1 = p.1 ∨ (move p).1 = step k p.1) :
    ComputableInPolyTime (fun s => ((move)^[(names s).length] (s,false)).1) M M := by
  let budget := (length_list N).comp names_poly
  let start : ComputableInPolyTime (fun s : State => (s,false)) M H :=
    id'.prod (const (encOut := B) false)
  have grows : PolyBounded (fun s : State => (M s).length) growth :=
    ((PolyBounded.const 128).mul .self).add (.const 168)
  have size : PolyBounded (fun s : State => (M s).length)
      (fun s => 2 * ((M s).length + (names s).length * growth s) + 2) :=
    ((PolyBounded.const 2).mul (PolyBounded.self.add (budget.polyBounded.mul grows))).add (.const 2)
  have compiled : ComputableInPolyTime (fun s : State => (move)^[(names s).length] (s,false)) M H :=
    (iterate_spec budget start machine
      (fun original i p => names p.1 ⊆ names original ∧
        (M p.1).length ≤ (M original).length + i * growth original)
      (fun s => ⟨fun _ h => h,by simp⟩)
      (fun original i p _ inv => by
        rcases moves p with same | next
        · rw [same]
          exact ⟨inv.1,inv.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)⟩
        · rw [next]
          refine ⟨fun v used => inv.1 ((step_names k p.1) used),?_⟩
          exact (step_growth inv.1).trans (by
            simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
              Nat.add_le_add_right inv.2 (growth original)))
      size
      (fun original i p hi inv => by
        change i ≤ (names original).length at hi
        have capped := inv.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
        change (encPair M B p).length ≤ _
        rw [length_encPair]
        simp only [encBool_apply,List.length_singleton]
        omega)).1
  exact (fst M B).comp compiled

theorem close_poly (k : Nat) : ComputableInPolyTime (close k) M M :=
  repeat_poly k (tick k) (tick_poly k) (tick_moves k)

private theorem ready_poly (k : Nat) : ComputableInPolyTime (ready k) M B := by
  have affine := unary_le' ((length_list E).comp (fst G C)) (const (encOut := encUnary) k)
  have thin : ComputableInPolyTime (fun q : State × Clause Nat => decide (q.2.length ≤ 2))
      (encPair M R) B :=
    unary_le' ((length_list L).comp (snd M R)) (const (encOut := encUnary) 2)
  exact bool_and' affine (allWithInput (test := fun (_ : State) r => decide (r.length ≤ 2)) (snd G C) thin)

private theorem quick_poly (k : Nat) : ComputableInPolyTime (quick k) M B :=
  bool_and' (ready_poly k) ((listIsEmpty' E).comp (fst G C))

private theorem solve_tick_poly (k : Nat) : ComputableInPolyTime (solveTick k) H H :=
  ((quick_poly k).comp (fst M B)).ite
    ((fst M B).prod (const (encOut := B) true)) (tick_poly k)

theorem reduce_for_solve_poly (k : Nat) : ComputableInPolyTime (reduceForSolve k) M M :=
  repeat_poly k (solveTick k) (solve_tick_poly k) (solve_tick_moves k)

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) M O :=
  (solve_direct_poly k).comp ((reduce_for_solve_poly k).comp BatchRepair.expose_poly)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.PairPeel

