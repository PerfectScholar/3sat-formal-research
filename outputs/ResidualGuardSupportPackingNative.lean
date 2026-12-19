import ResidualGuardSupportPackingRun
import NativeReducerCombinators

namespace CanonicalResidual.GuardSupport.Packing

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Signal := Literal Nat
private abbrev encSignal := encPair encNat encBool
private abbrev encPick := encPair encPorts encSignal
private abbrev encPicks := encList encPick
private abbrev encTwo := encPair encPick encPick
private abbrev encState := encPair encCNF encPorts
private abbrev encCheck := encPair encCNF encPicks

private theorem overlaps_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => overlaps p.1 p.2)
    (encPair encPorts encPorts) encBool := by
  let arg := encPair encPorts encPorts
  exact anyWithInput (test := fun (p : Clause Nat × Clause Nat) x => decide (x ∈ p.2))
    (fst encPorts encPorts) (contains (fst arg encSignal).snd' (snd arg encSignal))

private theorem touches_poly : ComputableInPolyTime (fun p : List (Pick Signal) × Clause Nat => touches p.1 p.2)
    (encPair encPicks encPorts) encBool := by
  let arg := encPair encPicks encPorts
  let q := fst arg encPick
  let p := snd arg encPick
  have check : ComputableInPolyTime (fun x : (List (Pick Signal) × Clause Nat) × Pick Signal =>
      overlaps x.2.1 x.1.2) (encPair arg encPick) encBool :=
    overlaps_poly.comp (p.fst'.prod q.snd')
  exact anyWithInput (test := fun (s : List (Pick Signal) × Clause Nat) x => overlaps x.1 s.2)
    (fst encPicks encPorts) check

private theorem hits_poly : ComputableInPolyTime (fun p : List (Pick Signal) × Clause Nat => hits p.1 p.2)
    (encPair encPicks encPorts) encBool := by
  let arg := encPair encPicks encPorts
  let q := fst arg encPick
  let p := snd arg encPick
  exact anyWithInput (test := fun (s : List (Pick Signal) × Clause Nat) x => decide (x.2 ∈ s.2))
    (fst encPicks encPorts) (contains q.snd' p.snd')

private theorem clears_poly : ComputableInPolyTime (fun p : CNF Nat × List (Pick Signal) => clears p.1 p.2)
    encCheck encBool := by
  let pair := (fst encCheck encPorts).snd'.prod (snd encCheck encPorts)
  exact allWithInput (test := fun (p : CNF Nat × List (Pick Signal)) r => !touches p.2 r || hits p.2 r)
    (fst encCNF encPicks) (bool_or' (bool_not.comp (touches_poly.comp pair)) (hits_poly.comp pair))

theorem remaining_poly : ComputableInPolyTime (fun p : CNF Nat × List (Pick Signal) => remaining p.1 p.2)
    encCheck encCNF := by
  let pair := (fst encCheck encPorts).snd'.prod (snd encCheck encPorts)
  exact filterWithInput (test := fun (p : CNF Nat × List (Pick Signal)) r => !touches p.2 r)
    (fst encCNF encPicks) (bool_not.comp (touches_poly.comp pair))

private theorem choices_poly : ComputableInPolyTime (choices (α := Signal)) encCNF encPicks := by
  have row : ComputableInPolyTime (fun r : Clause Nat => r.map (fun p => (r,p))) encPorts encPicks :=
    mapWithInput (f := fun (r : Clause Nat) p => (r, p)) id'
      ((fst encPorts encSignal).prod (snd encPorts encSignal))
  exact flatMapWithInput (f := fun (_ : CNF Nat) r => r.map (fun p => (r,p))) id'
    (row.comp (snd encCNF encPorts))

private theorem orderedPairs_poly : ComputableInPolyTime (orderedPairs (α := Signal)) encPicks (encList encTwo) := by
  let ctx := encPair encPicks encPick
  have row : ComputableInPolyTime (fun p : List (Pick Signal) × Pick Signal => p.1.map (fun q => (p.2,q)))
      ctx (encList encTwo) :=
    mapWithInput (f := fun (p : List (Pick Signal) × Pick Signal) q => (p.2,q)) (fst encPicks encPick)
      ((fst ctx encPick).snd'.prod (snd ctx encPick))
  exact flatMapWithInput (f := fun ps (p : Pick Signal) => ps.map (fun q => (p,q))) id' row

private theorem chooseOne_poly : ComputableInPolyTime (chooseOne (α := Signal)) encCNF (encOption encPick) := by
  let entry := snd encCNF encPick
  have check := clears_poly.comp ((fst encCNF encPick).prod (cons' entry (const [])))
  exact findWithInput (test := fun f p => clears f [p]) choices_poly check

private theorem chooseTwo_poly : ComputableInPolyTime (chooseTwo (α := Signal)) encCNF (encOption encTwo) := by
  let all := fst encCNF encTwo
  let q := snd encCNF encTwo
  have apart := bool_not.comp (overlaps_poly.comp (q.fst'.fst'.prod q.snd'.fst'))
  have clear := clears_poly.comp (all.prod (cons' q.fst' (cons' q.snd' (const []))))
  exact findWithInput (test := pairOK) (orderedPairs_poly.comp choices_poly) (bool_and' apart clear)

theorem choose_poly : ComputableInPolyTime (choose (α := Signal)) encCNF (encOption encPicks) := by
  let q := snd encCNF encTwo
  have two := optionMapWithInput (encC := encPicks) (f := fun (_ : CNF Nat) p => [p.1,p.2])
    chooseTwo_poly (cons' q.fst' (cons' q.snd' (const [])))
  have one := (optionSome encPicks).comp (cons' (snd encCNF encPick) (const []))
  have run := optionElimWithInput (body := fun (_ : CNF Nat) x => some [x]) chooseOne_poly two one
  exact run.of_enc_eq (fun f => by cases h : chooseOne f <;> simp [choose,h])

private theorem advance_poly : ComputableInPolyTime (advance (α := Signal)) encState encState := by
  let s := fst encState encPicks
  let ps := snd encState encPicks
  have newRows := remaining_poly.comp (s.fst'.prod ps)
  have seeds := (ComputableInPolyTime.map (snd encPorts encSignal)).comp ps
  have newSeeds := listAppend' seeds s.snd'
  have run := optionElimWithInput (body := fun (state : State Signal) picks =>
    (remaining state.1 picks, picks.map Prod.snd ++ state.2))
    (choose_poly.comp (fst encCNF encPorts)) id' (newRows.prod newSeeds)
  exact run.of_enc_eq (fun state => by cases h : choose state.1 <;> simp [advance,h])

private theorem seed_encoding (xs : List Signal) (n : Nat)
    (each : ∀ p ∈ xs, (encSignal p).length ≤ n) : (encPorts xs).length ≤ xs.length * (2*n+1) := by
  induction xs with
  | nil => simp [encPorts]
  | cons p tail ih =>
    have hp := each p List.mem_cons_self
    have ht := ih (fun q h => each q (List.mem_cons_of_mem p h))
    change (encList encSignal (p :: tail)).length ≤ _
    rw [encList_cons, List.length_append, length_frame]
    change 2*(encSignal p).length+1+(encPorts tail).length ≤ (tail.length+1)*(2*n+1)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem rounds_storage (f : CNF Nat) (k : Nat) (fuel : k ≤ f.length) :
    (encState (rounds f k)).length ≤
      2*(encCNF f).length+1 + (2*(encCNF f).length)*(2*(encCNF f).length+1) := by
  obtain ⟨rows, seeds, size⟩ := rounds_invariant f k
  have rowsBound : (encCNF (rounds f k).1).length ≤ (encCNF f).length :=
    length_encList_sublist encPorts rows
  have fuelBits : k ≤ (encCNF f).length := fuel.trans (length_le_length_encList encPorts f)
  have count := size.trans (Nat.mul_le_mul_left 2 fuelBits)
  have bits := seed_encoding (rounds f k).2 (encCNF f).length (fun p hp => by
    obtain ⟨r, used, member⟩ := List.mem_flatten.mp (seeds hp)
    exact (length_le_encList_of_mem encSignal member).trans (length_le_encList_of_mem encPorts used))
  have seedBound := bits.trans (Nat.mul_le_mul_right (2*(encCNF f).length+1) count)
  rw [length_encPair]
  omega

theorem reduce_poly : ComputableInPolyTime (reduce (α := Signal)) encCNF encState := by
  let roundsCode := length_list encPorts
  have init : ComputableInPolyTime (start (α := Signal)) encCNF encState := id'.prod (const [])
  have linear : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => 2*(encCNF f).length) :=
    (PolyBounded.const 2).mul PolyBounded.self
  have bound := (linear.add (.const 1)).add (linear.mul (linear.add (.const 1)))
  exact iterate roundsCode init advance_poly bound (fun f k hk => rounds_storage f k hk)

private theorem answer_poly : ComputableInPolyTime (fun p : State Signal × Nat => answer p.1 p.2)
    (encPair encState encNat) (encOption encBool) := by
  let p := fst encState encNat
  let rows := p.fst'
  have paid := unary_to_binary.comp ((length_list encSignal).comp p.snd')
  have excess := binary_lt' (snd encState encNat) paid
  have failed := contains rows (const ([] : Clause Nat))
  have ended := decide_eq' rows (const ([] : CNF Nat))
  have run := (bool_or' excess failed).ite (const (encOut := encOption encBool) (some false))
    (ended.ite (const (some true)) (const none))
  exact run.of_enc_eq (fun q => by
    have emptyEq : decide (q.1.1 = []) = q.1.1.isEmpty := by cases q.1.1 <;> rfl
    simp only [answer, Function.comp_apply, emptyEq])

def solve (q : Packet) : Option Bool := answer (reduce q.1) q.2

theorem solve_exact (q : Packet) {bit : Bool} (found : solve q = some bit) :
    bit = true ↔ q ∈ SmallSupport :=
  (answer_exact found).trans (rounds_exact q.1 q.1.length q.2)

theorem solve_poly : ComputableInPolyTime solve encPacket (encOption encBool) :=
  answer_poly.comp ((reduce_poly.comp (fst encCNF encNat)).prod (snd encCNF encNat))

def probeThree (f : CNF Nat) : Option Bool := solve (prepareThree f)

theorem probeThree_exact (f : CNF Nat) {bit : Bool} (found : probeThree f = some bit) :
    bit = true ↔ f ∈ ThreeSAT :=
  (solve_exact (prepareThree f) found).trans (prepareThree_exact f).symm

theorem probeThree_poly : ComputableInPolyTime probeThree encCNF (encOption encBool) :=
  solve_poly.comp prepareThree_poly

end CanonicalResidual.GuardSupport.Packing

#print axioms CanonicalResidual.GuardSupport.Packing.reduce_poly
#print axioms CanonicalResidual.GuardSupport.Packing.probeThree_exact
#print axioms CanonicalResidual.GuardSupport.Packing.probeThree_poly
