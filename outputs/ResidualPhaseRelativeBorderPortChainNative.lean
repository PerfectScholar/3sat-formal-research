import ResidualPhaseRelativeBorderPortChainPoint

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NeutralCycle (Gate)

private abbrev C := encCNF
private abbrev V := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encList V
private abbrev G := encodeGate
private abbrev S := encodeRegion
private abbrev E := encodeNet
private abbrev A := encPair E encBits
private abbrev Phase := Network × List Bool

set_option maxHeartbeats 1150000

private theorem chunk_poly : ComputableInPolyTime chunk L D := by
  let atom := binary_add' (fst V encBool) (const 2)
  have yes := cons' atom (const [1])
  have no := cons' (const 0) (cons' atom (const []))
  exact (snd V encBool).ite yes no

private theorem word_poly : ComputableInPolyTime word R D :=
  (listIsEmpty' L).ite (const [0,1])
    (flatMapWithInput (f := fun (_ : Clause Nat) l => chunk l) id' (chunk_poly.comp (snd R L)))

private theorem chain_poly : ComputableInPolyTime (chainFrom 0) D S := by
  let index := unary_to_binary.comp (snd V encUnary)
  let bit := fst V encUnary
  have gate := index.prod ((binary_add' index (const 1)).prod bit)
  exact (map gate).comp (zipIdx V)

private theorem low_poly : ComputableInPolyTime low V S := by
  have next := binary_add' id' (const 1)
  have later := binary_add' id' (const 2)
  have first : ComputableInPolyTime (fun n : Nat => (0,n+1,1)) V G :=
    (const 0).prod (next.prod (const 1))
  have second : ComputableInPolyTime (fun n : Nat => (0,n+2,1)) V G :=
    (const 0).prod (later.prod (const 1))
  have third : ComputableInPolyTime (fun n : Nat => (n+1,n+2,0)) V G :=
    next.prod (later.prod (const 0))
  exact cons' first (cons' second (cons' third (const [])))

private theorem high_poly : ComputableInPolyTime high V S := by
  have next := binary_add' id' (const 3)
  have later := binary_add' id' (const 4)
  have first : ComputableInPolyTime (fun n : Nat => (n,n+3,0)) V G :=
    id'.prod (next.prod (const 0))
  have second : ComputableInPolyTime (fun n : Nat => (n,n+4,0)) V G :=
    id'.prod (later.prod (const 0))
  have third : ComputableInPolyTime (fun n : Nat => (n+3,n+4,1)) V G :=
    next.prod (later.prod (const 1))
  exact cons' first (cons' second (cons' third (const [])))

theorem bundle_poly : ComputableInPolyTime bundle R S := by
  have count := unary_to_binary.comp ((length_list V).comp word_poly)
  exact listAppend' (listAppend' (chain_poly.comp word_poly) (low_poly.comp count)) (high_poly.comp count)

theorem compile_poly : ComputableInPolyTime compile C E :=
  computableInPolyTime_all_length_le 3 |>.ite (map bundle_poly) (const [bundle []])

private theorem support_poly : ComputableInPolyTime support E C := by
  let external := (snd V (encPair V V)).snd'
  let name := binary_sub' external (const 2)
  have row : ComputableInPolyTime boundaryRow G R := cons' (name.prod (const true)) (const [])
  have byRegion := map row
  exact flatMapWithInput (f := fun (_ : Network) gs => gs.map boundaryRow) id' (byRegion.comp (snd E S))

private theorem read_poly : ComputableInPolyTime (fun p : Phase × Nat =>
    read (assigned p.1.1 p.1.2) p.2) (encPair A V) encBool := by
  let input := fst A V
  let symbol := snd A V
  have supportRows := support_poly.comp input.fst'
  have fromWitness := SAT.computableInPolyTime_assignment.comp
    ((supportRows.prod input.snd').prod (binary_sub' symbol (const 2)))
  have table := (binary_le' symbol (const 1)).ite (beq symbol (const 1)) fromWitness
  apply table.of_enc_eq
  intro p
  change encBool (read (assigned p.1.1 p.1.2) p.2) =
    encBool (if decide (p.2≤1)=true then p.2==1 else assigned p.1.1 p.1.2 (p.2-2))
  obtain ⟨x,k⟩ := p
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => simp [read]

theorem verify_poly : ComputableInPolyTime verify A encBool := by
  let query := encPair A S
  let args := fst query G
  let gate := snd query G
  have phase := bool_not.comp (read_poly.comp (args.fst'.prod gate.snd'.snd'))
  have row := cons' (gate.fst'.prod phase) (cons' (gate.snd'.fst'.prod phase) (const []))
  have binary := mapWithInput (f := fun (p : Phase × List Gate) g => binaryRow (assigned p.1.1 p.1.2) g)
    (snd A S) row
  exact allWithInput (test := fun (p : Phase) gs => TwoSAT.solve (cofactor (assigned p.1 p.2) gs))
    (fst E encBits) (TwoSAT.computableInPolyTime_solve.comp binary)

theorem boundarySAT_npComplete : NPComplete encodeInput boundarySAT := by
  let target (f : CNF Nat) : Input := ⟨compile f,compile_valid f⟩
  have native : ComputableInPolyTime target C encodeInput := compile_poly.of_enc_eq (fun _ => rfl)
  have front : PolyTimeReducible C encodeInput ThreeSAT boundarySAT :=
    ⟨target,native,fun f => (compile_exact f).symm⟩
  have project : ComputableInPolyTime (fun p : Input => p.val) encodeInput E := by
    obtain ⟨_,_,code⟩ := (id' : ComputableInPolyTime id E E).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encodeInput E boundarySAT rawBoundarySAT :=
    ⟨Subtype.val,project,fun _ => Iff.rfl⟩
  have inNP : rawBoundarySAT ∈ NP E := ⟨Polynomial.X,verify,verify_poly,isVerifier⟩
  exact ⟨PolyTimeReducible.mem_NP back inNP,ThreeSAT_npComplete.2.trans front⟩

theorem P_eq_NP_of_boundary_solver (ask : Input → Bool) (native : ComputableInPolyTime ask encodeInput encBool)
    (correct : ∀ x, ask x=true ↔ Feasible x.val)
    {A : Type} (encoding : A ↪ List Bool) : P encoding=NP encoding :=
  boundarySAT_npComplete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun x => (correct x).symm⟩) encoding

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain
