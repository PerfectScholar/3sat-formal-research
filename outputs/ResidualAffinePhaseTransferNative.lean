import ResidualAffinePhaseTransfer

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encEqn encSystem)
open AffineClauseLearning (pin pin_poly)
open AffineClauseVolume (Satisfiable)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope)

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev A := encList N
private abbrev Q := encQuery
private abbrev P := encPair N B
private abbrev W := encPair B (encPair B B)
private abbrev H := encPair (encPair B B) (encPair B B)
private abbrev T := encPair H H
private abbrev U := encPair T (encPair W B)
private abbrev F := encPair W B
private abbrev Sc := encPair N (encPair N N)
private abbrev D := encPair Sc T
private abbrev L := encList D
private abbrev I := encPair D P
private abbrev M := encPair (encPair L G) P
private abbrev V := encOption B

set_option maxHeartbeats 1100000

theorem slots_poly : ComputableInPolyTime (fun p : Scope × Nat => slots p.1 p.2) (encPair Sc N) W := by
  let s := fst Sc N
  let v := snd Sc N
  exact (beq s.fst' v).prod ((beq s.snd'.fst' v).prod (beq s.snd'.snd' v))

theorem localRows_poly : ComputableInPolyTime localRows U (encList F) := of_finite _

theorem catalog_poly : ComputableInPolyTime catalog C L := by
  let s := snd C Sc
  have row := s.prod BinaryTorsoPath.TwoCut.ScopedFlips.table_poly
  exact mapWithInput (f := fun f s => (s,BinaryTorsoPath.TwoCut.ScopedFlips.tableAt f s))
    BinaryTorsoPath.TwoCut.ScopedFlips.scopeList_poly row

theorem affineRow_poly : ComputableInPolyTime (fun p : Scope × Form => affineRow p.1 p.2) (encPair Sc F) E := by
  let s := fst Sc F
  let n := (snd Sc F).fst'
  let empty := const ([] : List Nat) (encIn := encPair Sc F) (encOut := A)
  let xs := n.fst'.ite (cons' s.fst' empty) empty
  let ys := n.snd'.fst'.ite (cons' s.snd'.fst' empty) empty
  let zs := n.snd'.snd'.ite (cons' s.snd'.snd' empty) empty
  have pack : ComputableInPolyTime (fun p : List Nat × Bool => (⟨p.1,p.2⟩ : Eqn)) (encPair A B) E := by
    fun_prop
  exact pack.comp ((listAppend' (listAppend' xs ys) zs).prod (snd Sc F).snd')

theorem scopeRows_poly : ComputableInPolyTime
    (fun p : (Scope × BinaryTorsoPath.TwoCut.ScopedFlips.Table) × (Nat × Bool) =>
    scopeRows p.1 p.2) I G := by
  let p := fst D P
  let c := snd D P
  have active := slots_poly.comp (p.fst'.prod c.fst')
  have forms := localRows_poly.comp (p.snd'.prod (active.prod c.snd'))
  have pack := affineRow_poly.comp ((fst I F).fst'.fst'.prod (snd I F))
  exact mapWithInput (encIn := I) (encA := F)
    (f := fun p r => affineRow p.1.1 r) forms pack

theorem compileCatalog_poly : ComputableInPolyTime (fun p : Catalog × (Nat × Bool) =>
    compileCatalog p.1 p.2) (encPair L P) G := by
  let p := fst (encPair L P) D
  let t := snd (encPair L P) D
  have each := scopeRows_poly.comp (t.prod p.snd')
  exact flatMapWithInput (encIn := encPair L P) (encA := D) (encB := E)
    (f := fun p row => scopeRows row p.2) (fst L P) each

theorem maskSystem_poly : ComputableInPolyTime (fun p : (Catalog × AffineRows.Equations) × (Nat × Bool) =>
    maskSystem p.1.1 p.1.2 p.2) M G := by
  let data := fst (encPair L G) P
  let c := snd (encPair L G) P
  have gate := pin_poly.comp (c.fst'.prod (const true))
  have kernel := Orbit.kernel_poly.comp data.snd'
  have rows := compileCatalog_poly.comp (data.fst'.prod c)
  exact cons' gate (listAppend' kernel rows)

private theorem labels_poly : ComputableInPolyTime labels Q A :=
  (AutarkyProfile.dedup_poly N).comp (listAppend' (AffineRows.labels_poly.comp (fst G C))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)))

theorem choices_poly : ComputableInPolyTime choices Q (encList P) := by
  have both : ComputableInPolyTime (fun v : Nat => [(v,false),(v,true)]) N (encList P) := by
    exact cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))
  exact flatMapWithInput (f := fun (_ : Query) v => [(v,false),(v,true)]) labels_poly (both.comp (snd Q N))

theorem cutBoard_poly : ComputableInPolyTime (fun p : (Catalog × AffineRows.Equations) × (Nat × Bool) =>
    cutBoard p.1.1 p.1.2 p.2) M G := by
  let c := snd (encPair L G) P
  let board := (fst (encPair L G) P).snd'
  have unit := pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (XORSAT.computableInPolyTime_solve.comp maskSystem_poly).ite (cons' unit board) board

private theorem cutBoard_growth (tables : Catalog) (rows : AffineRows.Equations) (c : Nat × Bool) :
    (G (cutBoard tables rows c)).length ≤ (G rows).length + (8 * (P c).length + 13) := by
  unfold cutBoard
  split
  · have head : (N c.1).length ≤ (P c).length := length_le_encPair_left N B c
    change (encList E (pin (c.1,!c.2) :: rows)).length ≤ _
    rw [encList_cons,List.length_append,length_frame,encAffineEquation_apply,length_encPair]
    change 2 * (2 * (encList N [c.1]).length + 1 + (B (!c.2)).length) + 1 +
      (G rows).length ≤ _
    rw [encList_cons,List.length_append,length_frame]
    simp only [encList_nil,encBool_apply,List.length_singleton,List.length_nil]
    omega
  · omega

theorem reduce_poly : ComputableInPolyTime reduce Q Q := by
  let input := encPair Q C
  let q := fst Q C
  let padded := snd Q C
  have tasks : ComputableInPolyTime (fun p : Query × CNF Nat => choices p.1) input (encList P) :=
    choices_poly.comp q
  let growth (p : Query × CNF Nat) := 8 * (encList P (choices p.1)).length + 13
  have bounded : PolyBounded (fun p => (input p).length) growth :=
    ((PolyBounded.const 8).mul tasks.polyBounded_length).add (.const 13)
  have sizeStep (p : Query × CNF Nat) (rows : AffineRows.Equations) (c : Nat × Bool) (seen : c ∈ choices p.1) :
      (G (cutBoard (catalog p.2) rows c)).length ≤ (G rows).length + growth p := by
    have len := length_le_encList_of_mem P seen
    have add := cutBoard_growth (catalog p.2) rows c
    dsimp only [growth]
    omega
  have loop : ComputableInPolyTime (fun p : Query × CNF Nat =>
      (choices p.1).foldl (cutBoard (catalog p.2)) p.1.1) input G :=
    foldlWith_of_bounded_growth (encIn := input) (encA := P) (encL := encList P) (encB := G)
      (step := cutBoard) (catalog_poly.comp padded) tasks q.fst' cutBoard_poly bounded sizeStep
  have fits := BinaryTorsoPath.TwoCut.ScopedFlips.width_poly.comp padded
  have finish := fits.ite (loop.prod q.snd') q
  exact finish.comp (id'.prod (Orbit.pad_poly.comp (snd G C)))

def direct (k : Nat) (q : Query) : Option Bool := Orbit.solve k (reduce q)

theorem direct_exact {k : Nat} {q : Query} {b : Bool} (ok : direct k q = some b) :
    b = true ↔ Satisfiable q := (Orbit.solve_exact ok).trans (reduce_sat q)

theorem direct_poly (k : Nat) : ComputableInPolyTime (direct k) Q V := (Orbit.solve_poly k).comp reduce_poly

def solve (k : Nat) (q : Query) : Option Bool :=
  (direct k q).orElse fun _ => Orbit.solve k q

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (hit : solve k q = some b) :
    b = true ↔ Satisfiable q := by
  cases h : direct k q with
  | none => exact Orbit.solve_exact (by simpa [solve,h] using hit)
  | some c =>
    have eq : c = b := by simpa [solve,h] using hit
    exact eq ▸ direct_exact h

theorem solve_retains {k : Nat} {q : Query} {b : Bool} (old : Orbit.solve k q = some b) :
    solve k q = some b := by
  cases h : direct k q with
  | none => simpa [solve,h] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr ((direct_exact h).trans (Orbit.solve_exact old).symm)
    simp [solve,h,same]

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Q V := by
  have stay := (optionSome B).comp (snd Q B)
  exact (optionElimWithInput (body := fun (_ : Query) b => some b) (direct_poly k)
    (Orbit.solve_poly k) stay).of_enc_eq (fun q => by unfold solve; cases direct k q <;> rfl)

def decideCNF (f : CNF Nat) : Option Bool := solve 4 (AffineClauseBatch.body f).2

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (hit : decideCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (AffineClauseBatch.body_exact f))

theorem decideCNF_poly : ComputableInPolyTime decideCNF C V :=
  (solve_poly 4).comp (AffineClauseBatch.body_poly.snd')

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer
