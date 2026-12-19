import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitEnumeration
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev Ks := encList K
private abbrev D := encCharge
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encModel
private abbrev Ts := encTermPackets
private abbrev F := Activation.encFrame

def packetPorts (ps : List TermPacket) (i : Nat) : Key :=
  (atSlot (2*ps.length) (2*i) 0, atSlot (2*ps.length) (2*i+1) 1)

def packetDiagonal (ps : List TermPacket) (i : Nat) : Charges :=
  if (ps.getD i (pack (.square 0))).1 then [((packetPorts ps i).1,1)] else []

def packetInteraction (ps : List TermPacket) (i : Nat) : List Coupling :=
  let p := ps.getD i (pack (.square 0))
  if p.1 then [] else [(packetPorts ps i,if p.2.2 then -1 else 1)]

def packetModel (ps : List TermPacket) : Model :=
  let ix := List.range ps.length
  let ws := packetSync ps
  (ix.flatMap (packetDiagonal ps) ++ glueCharges 2 ws,
   ix.flatMap (packetInteraction ps) ++ glueBonds 2 ws)

private theorem packet_ports_exact (ts : List UnitTerm) (i : Fin ts.length) :
    packetPorts (ts.map pack) i.val = (terminal (port i false),terminal (port i true)) := by
  have even : (2*i.val)%2 = 0 := by omega
  have odd : (2*i.val+1)%2 = 1 := by omega
  simp [packetPorts,atSlot,terminal,address,port,even,odd]

theorem packet_model_exact (ts : List UnitTerm) : packetModel (ts.map pack) = unitModel ts := by
  have ds : (List.range ts.length).flatMap (packetDiagonal (ts.map pack)) =
      (List.finRange ts.length).flatMap (terminalDiagonals ts) := by
    apply flat_range
    intro i
    have room : i.val < (ts.map pack).length := by simpa only [List.length_map] using i.isLt
    simp only [packetDiagonal,List.getD_eq_getElem _ _ room,List.getElem_map,packet_ports_exact,terminalDiagonals]
    cases ts[i.val] <;> rfl
  have bs : (List.range ts.length).flatMap (packetInteraction (ts.map pack)) =
      (List.finRange ts.length).flatMap (terminalInteractions ts) := by
    apply flat_range
    intro i
    have room : i.val < (ts.map pack).length := by simpa only [List.length_map] using i.isLt
    simp only [packetInteraction,List.getD_eq_getElem _ _ room,List.getElem_map,packet_ports_exact,terminalInteractions]
    cases ts[i.val] <;> rfl
  simp only [packetModel,List.length_map,packet_sync_exact,ds,bs,unitModel]

private theorem packet_ports_poly : ComputableInPolyTime (fun p : List TermPacket × Nat => packetPorts p.1 p.2)
    (encPair Ts N) K := by
  let ps := fst Ts N
  let i := snd Ts N
  let n := binary_mul' (const 2) ((length_list_binary encTermPacket).comp ps)
  let index := binary_mul' (const 2) i
  let left := at_slot_poly.comp ((n.prod index).prod (const 0))
  let right := at_slot_poly.comp ((n.prod (binary_add' index (const 1))).prod (const 1))
  exact left.prod right

private theorem packet_diagonal_poly :
    ComputableInPolyTime (fun p : List TermPacket × Nat => packetDiagonal p.1 p.2) (encPair Ts N) Ds := by
  let code := listGetD_binary (encA := encTermPacket) (pack (.square 0)) (fst Ts N) (snd Ts N)
  let row := packet_ports_poly.fst'.prod (const (encOut := I) 1)
  exact code.fst'.ite (cons' row (const [])) (const [])

private theorem packet_interaction_poly :
    ComputableInPolyTime (fun p : List TermPacket × Nat => packetInteraction p.1 p.2) (encPair Ts N) Ws := by
  let code := listGetD_binary (encA := encTermPacket) (pack (.square 0)) (fst Ts N) (snd Ts N)
  let sign := code.snd'.snd'.ite (const (encOut := I) (-1)) (const 1)
  let row := packet_ports_poly.prod sign
  exact code.fst'.ite (const []) (cons' row (const []))

private theorem sync_charges_poly : ComputableInPolyTime (glueCharges 2) Ks Ds := by
  let key := snd Ks K
  let left := key.fst'.prod (const (encOut := I) 2)
  let right := key.snd'.prod (const (encOut := I) 2)
  exact flatMapWithInput (f := fun (_ : List Key) p => [(p.1,2),(p.2,2)]) id'
    (cons' left (cons' right (const [])))

private theorem sync_bonds_poly : ComputableInPolyTime (glueBonds 2) Ks Ws :=
  map ((id' (encIn := K)).prod (const (encOut := I) (-4)))

theorem packet_model_poly : ComputableInPolyTime packetModel Ts M := by
  let ix := binary_range_from_unary (length_list encTermPacket)
  let ds := flatMapWithInput (f := packetDiagonal) ix packet_diagonal_poly
  let bs := flatMapWithInput (f := packetInteraction) ix packet_interaction_poly
  exact (listAppend' ds (sync_charges_poly.comp packet_sync_poly)).prod
    (listAppend' bs (sync_bonds_poly.comp packet_sync_poly))

def compileFrame (m : Model) : Energy × List Key :=
  ((constant m.1-1,compile m),(vertices m).map pairOf)

theorem compile_frame_poly : ComputableInPolyTime compileFrame M F := by
  let a := binary_mul' (const 2) (id' (encIn := N))
  let pair : ComputableInPolyTime pairOf N K := a.prod (binary_add' a (const 1))
  exact model_energy_poly.prod ((map pair).comp vertices_native_poly)

def cappedFrame (q : Nat × Model) : Energy × List Key := compileFrame (packetModel (cappedPackets q))

theorem capped_frame_poly : ComputableInPolyTime cappedFrame encCappedModel F :=
  compile_frame_poly.comp (packet_model_poly.comp capped_packets_poly)

theorem capped_frame_exact (m : Model) {cap : Nat} (fits : magnitude m ≤ cap) : cappedFrame (cap,m) = unitFrame m := by
  rw [cappedFrame,capped_packets_exact m fits,packet_model_exact]
  rfl

#print axioms packet_model_exact
#print axioms packet_model_poly
#print axioms compile_frame_poly
#print axioms capped_frame_poly
#print axioms capped_frame_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native
