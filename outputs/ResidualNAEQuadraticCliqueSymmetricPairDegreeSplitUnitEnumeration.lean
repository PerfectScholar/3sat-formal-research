import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitPackets
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitIncidence

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev Ts := encTermPackets

def packetLabel (ps : List TermPacket) (i : Nat) : Nat :=
  let p := ps.getD (i/2) (pack (.square 0))
  if i%2 == 1 then p.2.1.2 else p.2.1.1

theorem packet_label_exact (ts : List UnitTerm) (i : Fin (2*ts.length)) :
    packetLabel (ts.map pack) i.val = termLabel ts i := by
  have room : i.val/2 < ts.length := by have h := i.isLt; omega
  have roomMap : i.val/2 < (ts.map pack).length := by simpa only [List.length_map] using room
  simp only [packetLabel,List.getD_eq_getElem _ _ roomMap,List.getElem_map,termLabel]
  cases ts[i.val/2] <;> simp [pack,UnitTerm.name]

def atSlot (n i slot : Nat) : Nat := i*width n+slot

def wireRow (n i : Nat) : List Key :=
  (List.range (width n-1)).map fun j => (atSlot n i j,atSlot n i (j+1))

def contactRow (ps : List TermPacket) (i : Nat) : List Key :=
  let n := 2*ps.length
  ((List.range n).filter fun j => decide (i < j) && (packetLabel ps i == packetLabel ps j)).map
    fun j => (atSlot n i (2*j+2),atSlot n j (2*i+3))

def packetSync (ps : List TermPacket) : List Key :=
  let ix := List.range (2*ps.length)
  (ix.flatMap (wireRow (2*ps.length))) ++ ix.flatMap (contactRow ps)

theorem fin_range_values (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem flat_range {α : Type} {n : Nat} {f : Nat → List α} {g : Fin n → List α}
    (agree : ∀ i : Fin n, f i.val = g i) : (List.range n).flatMap f = (List.finRange n).flatMap g := by
  rw [← fin_range_values n,List.flatMap_map]
  exact List.flatMap_congr (fun i _ => agree i)

theorem packet_sync_exact (ts : List UnitTerm) : packetSync (ts.map pack) = syncKeys ts := by
  rw [sync_keys_append]
  have wire : ((List.range (2*ts.length)).flatMap (wireRow (2*ts.length))) = wireKeys (2*ts.length) := by
    apply flat_range
    intro i
    rfl
  have contact : ((List.range (2*ts.length)).flatMap (contactRow (ts.map pack))) =
      contactKeys (termLabel ts) := by
    apply flat_range
    intro i
    simp only [contactRow,List.length_map]
    rw [← fin_range_values (2*ts.length),List.filter_map,List.map_map]
    have keep : ∀ j : Fin (2*ts.length),
        (decide (i.val < j.val) && (packetLabel (ts.map pack) i.val == packetLabel (ts.map pack) j.val)) =
          (decide (i < j) && (termLabel ts i == termLabel ts j)) := by
      intro j
      rw [packet_label_exact,packet_label_exact]
      rfl
    change (((List.finRange (2*ts.length)).filter fun j =>
      decide (i.val < j.val) && (packetLabel (ts.map pack) i.val == packetLabel (ts.map pack) j.val)).map _) = _
    simp only [keep]
    rfl
  simp only [packetSync,List.length_map,wire,contact]

theorem binary_range_from_unary {α : Type} {enc : α ↪ List Bool} {count : α → Nat}
    (bound : ComputableInPolyTime count enc U) :
    ComputableInPolyTime (fun a => List.range (count a)) enc (encList N) :=
  ((map unary_to_binary).comp (unary_range' bound)).of_enc_eq (fun _ => by simp)

private theorem wire_span_poly : ComputableInPolyTime (fun n => width n-1) U U :=
  (unary_add' (unary_mul' (const 2) id') (const 1)).of_enc_eq
    (fun n => congrArg U (by unfold width; omega))

private theorem width_bin_poly : ComputableInPolyTime width N N :=
  binary_add' (binary_mul' (const 2) id') (const 2)

theorem at_slot_poly : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => atSlot p.1.1 p.1.2 p.2)
    (encPair (encPair N N) N) N := by
  let env := fst (encPair N N) N
  exact binary_add' (binary_mul' env.snd' (width_bin_poly.comp env.fst')) (snd (encPair N N) N)

private theorem wire_row_poly : ComputableInPolyTime (fun p : Nat × Nat => wireRow p.1 p.2) (encPair U N) Ks := by
  let C := encPair U N
  let context := (fst C N)
  let n := unary_to_binary.comp context.fst'
  let i := context.snd'
  let j := snd C N
  let left := at_slot_poly.comp ((n.prod i).prod j)
  let right := at_slot_poly.comp ((n.prod i).prod (binary_add' j (const 1)))
  exact mapWithInput (f := fun (p : Nat × Nat) j => (atSlot p.1 p.2 j,atSlot p.1 p.2 (j+1)))
    (binary_range_from_unary (wire_span_poly.comp (fst U N))) (left.prod right)

private theorem packet_count_poly : ComputableInPolyTime (fun ps : List TermPacket => 2*ps.length) Ts U :=
  unary_mul' (const 2) (length_list encTermPacket)

private theorem packet_label_poly : ComputableInPolyTime (fun p : List TermPacket × Nat => packetLabel p.1 p.2)
    (encPair Ts N) N := by
  let i := snd Ts N
  let code := listGetD_binary (encA := encTermPacket) (pack (.square 0)) (fst Ts N) (binary_div' i (const 2))
  let odd := beq (binary_mod' i (const 2)) (const 1)
  exact odd.ite code.snd'.fst'.snd' code.snd'.fst'.fst'

private theorem contact_row_poly :
    ComputableInPolyTime (fun p : List TermPacket × Nat => contactRow p.1 p.2) (encPair Ts N) Ks := by
  let C := encPair Ts N
  let env := fst C N
  let i := env.snd'
  let j := snd C N
  let ps := env.fst'
  let n := unary_to_binary.comp (packet_count_poly.comp ps)
  let labelI := packet_label_poly.comp env
  let labelJ := packet_label_poly.comp (ps.prod j)
  let keep := bool_and' (binary_lt' i j) (beq labelI labelJ)
  let candidates := binary_range_from_unary (packet_count_poly.comp (fst Ts N))
  let active := filterWithInput
    (test := fun (p : List TermPacket × Nat) j => decide (p.2 < j) &&
      (packetLabel p.1 p.2 == packetLabel p.1 j)) candidates keep
  let left := at_slot_poly.comp ((n.prod i).prod (binary_add' (binary_mul' (const 2) j) (const 2)))
  let right := at_slot_poly.comp ((n.prod j).prod (binary_add' (binary_mul' (const 2) i) (const 3)))
  exact mapWithInput (f := fun (p : List TermPacket × Nat) j =>
    (atSlot (2*p.1.length) p.2 (2*j+2),atSlot (2*p.1.length) j (2*p.2+3))) active (left.prod right)

theorem packet_sync_poly : ComputableInPolyTime packetSync Ts Ks := by
  let ix := binary_range_from_unary packet_count_poly
  let wire := wire_row_poly.comp ((packet_count_poly.comp (fst Ts N)).prod (snd Ts N))
  have ws := flatMapWithInput (f := fun (ps : List TermPacket) i => wireRow (2*ps.length) i) ix wire
  have cs := flatMapWithInput (f := fun (ps : List TermPacket) i => contactRow ps i) ix contact_row_poly
  exact listAppend' ws cs

#print axioms packet_label_exact
#print axioms packet_sync_exact
#print axioms packet_sync_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native
