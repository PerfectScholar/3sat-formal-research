import ResidualConditionalPartitionAffineMergeCompile

namespace CanonicalResidual.ConditionalPartitionParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.AffineRelativeBasis (holds_append)

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encPair N (encPair N B)
private abbrev L := encList C
private abbrev S := encPair N (encPair L L)
private abbrev K := encPair B N
private abbrev P := encPair S N
private abbrev PP := encPair S (encPair N N)
private abbrev Ns := encList N
private abbrev G := XORSAT.encoding
private abbrev U := encPair S G

private theorem names_poly : ComputableInPolyTime names S Ns := by
  let s := id' (encIn := S)
  let cells := listAppend' s.snd'.fst' s.snd'.snd'
  let parsed := (map (fst N (encPair N B))).comp cells
  exact filterWithInput parsed
    (bool_not.comp (beq (snd S N) (fst S N).fst'))

private theorem tag_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × Nat => tagAt p.1 b p.2) P K :=
  class_on_phase_poly.comp ((fst S N).prod ((const b).prod (snd S N)))

private theorem ties_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × (Nat × Nat) => tagAt p.1 b p.2.1 == tagAt p.1 b p.2.2) PP B := by
  let s := fst S (encPair N N)
  let u := (snd S (encPair N N)).fst'
  let v := (snd S (encPair N N)).snd'
  exact beq ((tag_poly b).comp (s.prod u)) ((tag_poly b).comp (s.prod v))

private theorem agree_poly :
    ComputableInPolyTime (fun p : Switch × (Nat × Nat) => agree p.1 p.2.1 p.2.2) PP B :=
  beq (ties_poly false) (ties_poly true)

theorem recognize_poly : ComputableInPolyTime recognize S B := by
  let left := fst P N
  let right := snd P N
  let bind := left.fst'.prod (left.snd'.prod right)
  exact allWithInput names_poly (allWithInput (names_poly.comp (fst S N)) (agree_poly.comp bind))

private theorem leader_poly :
    ComputableInPolyTime (fun p : Switch × Nat => leader p.1 p.2) P N := by
  let key := snd S N
  let scan : ComputableInPolyTime (fun p : Switch × Nat =>
      (names p.1).find? (fun u => tagAt p.1 false u == tagAt p.1 false p.2)) P (encOption N) :=
    findWithInput (test := fun (p : Switch × Nat) u => tagAt p.1 false u == tagAt p.1 false p.2)
      (names_poly.comp (fst S N))
      ((ties_poly false).comp ((fst P N).fst'.prod ((snd P N).prod (fst P N).snd')))
  let build := optionElimWithInput (body := fun (_ : Switch × Nat) (u : Nat) => u)
    scan key (snd P N)
  exact build.of_enc_eq (fun p => by
    cases h : (names p.1).find? (fun u => tagAt p.1 false u == tagAt p.1 false p.2) <;>
      simp [leader,h])

theorem mergeBoard_poly : ComputableInPolyTime mergeBoard S G := by
  let columns := cons' (snd S N) (cons' leader_poly (const []))
  exact mapWithInput (f := fun s v => liftMask (s,[v,leader s v])) names_poly
    (liftMask_poly.comp ((fst S N).prod columns))

theorem merge_poly : ComputableInPolyTime merge S (encOption G) :=
  recognize_poly.ite ((optionSome G).comp mergeBoard_poly) (const none)

theorem merge_under_board {s : Switch} {F : Board} (hit : merge s = some F) (G : Board) (a : Assignment) :
    (F ++ G).Holds a ↔ Admits s a ∧ G.Holds a :=
  (holds_append ..).trans (and_congr (merge_exact hit a) Iff.rfl)

def exposingContext (s : Switch) (b : Bool) (u v : Nat) : Board :=
  [⟨[s.1],!b⟩,⟨[u,v],escape s b u u ^^ escape s b u v⟩]

private theorem exposingContext_exact (s : Switch) (b : Bool) (u v : Nat) (a : Assignment) :
    (exposingContext s b u v).Holds a ↔
      a s.1 = !b ∧ ((a u ^^ a v) = (escape s b u u ^^ escape s b u v)) := by
  simp [exposingContext,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false,Bool.add_eq_xor]

theorem changed_partition_false_sat {s : Switch} {b : Bool} {u v : Nat}
    (ug : u ≠ s.1) (vg : v ≠ s.1)
    (separate : tagAt s b u ≠ tagAt s b v) (tied : tagAt s (!b) u = tagAt s (!b) v) :
    (¬ ∃ a,Admits s a ∧ (exposingContext s b u v).Holds a) ∧
      ∀ F : Board,(∀ a,Admits s a → F.Holds a) →
        XORSAT.Satisfiable (F ++ exposingContext s b u v) := by
  constructor
  · rintro ⟨a,model,on⟩
    obtain ⟨pin,values⟩ := (exposingContext_exact ..).mp on
    have phase := admitted_phase.mp model
    rw [pin] at phase
    have expected := ((phase_exact ..).mp phase).2 u v ug vg tied
    exact escape_breaks_link ug separate (values.symm.trans expected)
  · intro F general
    refine ⟨escape s b u,(holds_append ..).mpr ⟨escape_in_every_affine_superset s b u general,?_⟩⟩
    exact (exposingContext_exact ..).mpr ⟨escape_guard s b u,rfl⟩

def solveMerged (p : Switch × Board) : Option Bool :=
  (merge p.1).map fun F => XORSAT.solve (F ++ p.2)

theorem solveMerged_total (s : Switch) (G : Board) :
    (∃ b,solveMerged (s,G) = some b) ↔ SamePartition s := by
  by_cases cert : recognize s = true
  · simp [solveMerged,merge,cert,(recognize_exact s).mp cert]
  · have bad : ¬ SamePartition s := fun yes => cert ((recognize_exact s).mpr yes)
    simp [solveMerged,merge,cert,bad]

theorem solveMerged_exact {s : Switch} {G : Board} {b : Bool}
    (hit : solveMerged (s,G) = some b) :
    b = true ↔ ∃ a,Admits s a ∧ G.Holds a := by
  cases compiled : merge s with
  | none => simp [solveMerged,compiled] at hit
  | some F =>
    have verdict : XORSAT.solve (F ++ G) = b := by simpa [solveMerged,compiled] using hit
    rw [← verdict,XORSAT.solve_eq_true_iff]
    exact exists_congr (merge_under_board compiled G)

theorem solveMerged_poly : ComputableInPolyTime solveMerged U (encOption B) := by
  let found := merge_poly.comp (fst S G)
  let extra := (fst U G).snd'
  let solved := XORSAT.computableInPolyTime_solve.comp (listAppend' (snd U G) extra)
  let body := (optionSome B).comp solved
  let eval := optionElimWithInput (body := fun (p : Switch × Board) (F : Board) =>
    some (XORSAT.solve (F ++ p.2))) found (const none) body
  exact eval.of_enc_eq (fun p => by cases h : merge p.1 <;> simp [solveMerged,h])

def parallelSigned : Switch :=
  (0,[(1,5,false),(2,5,false),(3,6,true),(4,6,false)],
     [(1,100,false),(2,100,true),(3,1,false),(4,1,false)])

theorem signed_stable_partition_compiles : recognize parallelSigned = true := by
  decide +kernel

theorem signed_stable_partition_decides :
    solveMerged (parallelSigned,[]) = some true ∧
      solveMerged (parallelSigned,[⟨[0],false⟩,⟨[1,2],true⟩]) = some false := by
  decide +kernel

theorem crossed_partition_escapes :
    recognize signedCycle = false ∧ ¬ Admits signedCycle (escape signedCycle false 1) ∧
      ∀ F : Board, (∀ a, Admits signedCycle a → F.Holds a) → F.Holds (escape signedCycle false 1) := by
  refine ⟨by decide +kernel, escape_not_admitted (v := 4) ?_ ?_ ?_ ?_,?_⟩
  · decide
  · decide
  · decide +kernel
  · decide +kernel
  · exact fun _ h => escape_in_every_affine_superset signedCycle false 1 h

end CanonicalResidual.ConditionalPartitionParity
