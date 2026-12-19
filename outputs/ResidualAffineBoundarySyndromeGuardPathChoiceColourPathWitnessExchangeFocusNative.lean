import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFocus
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeWholeNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1450000
set_option maxRecDepth 5100

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encPair N N
private abbrev Ps := encList K
private abbrev Ids := encList N
private abbrev ON := encOption N
private abbrev E := encPair K ON
private abbrev Es := encList E
private abbrev Q := encRequest
private abbrev P := encPair Q Ps
private abbrev Plan := encPair Es U
private abbrev TrackCode := encList (encPair (encPair (encOption N) B) (encPair (encOption N) B))

attribute [local irreducible] ComputableInPolyTime encList encPair outgoing in
theorem allEdges_poly :
    ComputableInPolyTime (fun p : Query × Picks => allEdges p.1 p.2) P Es := by
  let list := catalog_poly.comp (fst Q Ps)
  exact flatMapWithInput (f := fun (p : Query × Picks) (k : Pick) => outgoing p.1 p.2 k) list outgoing_poly

private theorem reverseEdge_poly : ComputableInPolyTime reverseEdge E Es := by
  let left := fst E N
  let destination := snd E N
  let key := destination.prod (const (encOut := N) 0)
  let target := (optionSome N).comp left.fst'.fst'
  let body := cons' (key.prod target) (const [])
  exact optionElimWithInput (body := fun (e : Edge) t => [((t,0),some e.1.1)])
    (snd K ON) (const []) body

theorem fromRoots_poly :
    ComputableInPolyTime (fun p : Edges × List Nat => fromRoots p.1 p.2) (encPair Es Ids) Es := by
  have root : ComputableInPolyTime (fun r : Nat => (((r,0),none) : Edge)) N E :=
    (id'.prod (const 0)).prod (const none)
  let seeds := (map root).comp (snd Es Ids)
  let back := flatMapWithInput (f := fun (_ : Edges × List Nat) e => reverseEdge e)
    (fst Es Ids) (reverseEdge_poly.comp (snd (encPair Es Ids) E))
  exact listAppend' seeds back

theorem focusMarks_poly :
    ComputableInPolyTime (fun p : Query × Picks => focusMarks p.1 p.2) P Es :=
  close_poly.comp (fromRoots_poly.comp (allEdges_poly.prod unmatched_poly))

theorem focusRows_poly :
    ComputableInPolyTime (fun p : Query × Picks => focusRows p.1 p.2) P Ids := by
  let count := (length_list TrackCode).comp (fst Q Ps).snd'
  let setup := focusMarks_poly.prod count
  have candidates : ComputableInPolyTime (fun p : Edges × Nat => List.range p.2) Plan Ids :=
    ((map unary_to_binary).comp (unary_range' (snd Es U))).of_enc_eq (fun _ => by simp)
  let check := known_poly.comp ((fst Plan N).fst'.prod (snd Plan N))
  have scan := filterWithInput (test := fun (p : Edges × Nat) r => known p.1 r) candidates check
  exact scan.comp setup

theorem reduceFocused_poly : ComputableInPolyTime reduceFocused Q Q :=
  restrictRows_poly.comp (id'.prod (focusRows_poly.comp (id'.prod sweep_poly)))

def reduceCNFFocused (f : CNF Nat) : CNF Nat :=
  let q := fromCNF f
  (focusRows q (sweep q)).map (fun i => f.getD i [])

private theorem fromCNF_focused (f : CNF Nat) :
    fromCNF (reduceCNFFocused f) = reduceFocused (fromCNF f) := by
  simp only [fromCNF,reduceCNFFocused,reduceFocused,restrictRows,List.map_map,Function.comp_def,Prod.mk.injEq,true_and]
  apply List.map_congr_left
  intro i _
  exact (List.getD_map f [] (fun c : Clause Nat => c.map literalCell)).symm

theorem reduceCNFFocused_exact (f : CNF Nat) : (reduceCNFFocused f).Satisfiable ↔ f.Satisfiable := by
  rw [← fromCNF_exact (reduceCNFFocused f),fromCNF_focused,reduceFocused_exact,fromCNF_exact]

theorem reduceCNFFocused_poly : ComputableInPolyTime reduceCNFFocused encCNF encCNF := by
  let q := fromCNF_poly
  let ids := focusRows_poly.comp (q.prod (sweep_poly.comp q))
  let enc := encList BatchBinary.encRow
  let row := listGetD_binary (encA := BatchBinary.encRow) (encL := enc) [] (fst enc N) (snd enc N)
  exact mapWithInput (f := fun f (i : Nat) => (f : CNF Nat).getD i []) ids row

private theorem raw_background (f : CNF Nat) : XORSAT.Satisfiable (fromCNF f).1 :=
  ⟨fun _ => false,by simp [fromCNF,AffineSystem.Holds]⟩

theorem reduceCNFFocused_no_larger (f : CNF Nat) : (reduceCNFFocused f).length ≤ (reduceCNF f).length := by
  let q := fromCNF f
  have size := (List.nodup_range.filter (known (focusMarks q (sweep q)))).length_le_of_subset
    (focused_subset_fullCut (raw_background f))
  simpa [reduceCNF,reduceCNFFocused,focusRows,q] using size

theorem reduceCNFFocused_clauses (f : CNF Nat) : reduceCNFFocused f ⊆ f := by
  intro c used
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  have room : i < f.length := by simpa [fromCNF] using (mem_focusRows.mp hi).1
  rw [List.getD_eq_getElem f [] room]
  exact List.getElem_mem room

theorem reduceCNFFocused_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ reduceCNFFocused f,c.length ≤ 3 :=
  fun c used => width c (reduceCNFFocused_clauses f used)

/-- A constrained component can lack a terminal of its own while remaining
    disconnected from every unmatched row. -/
def detachedComponent : CNF Nat :=
  [[(1,true),(2,true)],[(1,true)],[(0,true)],[(0,true)]]

theorem detached_component_removed :
    (reduceCNF detachedComponent).length = 4 ∧
      reduceCNFFocused detachedComponent = [[(0,true)],[(0,true)]] := by decide +kernel

theorem isolated_unit_removed :
    let f : CNF Nat := [[(1,true)],[(0,true)],[(0,true)]]
    (reduceCNF f).length = 3 ∧ reduceCNFFocused f = [[(0,true)],[(0,true)]] := by decide +kernel

theorem essential_component_retained :
    (reduceCNFFocused prefixTrap).length = prefixTrap.length := by decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
