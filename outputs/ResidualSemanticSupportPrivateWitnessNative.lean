import ResidualSemanticSupportPrivateWitness
import ResidualJointBoundaryUnateFourJointClosureNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjectionSupport (lists_poly)
open TwoTerminal (Names)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)
open WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
  (attemptFinish attempt_finish_exact attempt_finish_poly)

set_option maxHeartbeats 1550000
set_option maxRecDepth 17500

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Reg := encPair Ns Ns
private abbrev Q := encPair C Reg
private abbrev Seed := encPair C (encPair Ns N)
private abbrev Both := encPair C Ns

theorem grow_poly : ComputableInPolyTime (fun q : Query => grow q.1 q.2.1 q.2.2) Q Ns := by
  let f := fst C Reg
  let region := snd C Reg
  let neighbours := (CNF.computableInPolyTime_distinctVars N).comp
    (TwoTerminal.localRows_poly.comp (f.prod region.snd'))
  let ctx := encPair Q Ns
  let data := fst ctx N
  let v := snd ctx N
  let border := data.fst'.snd'.fst'
  let seen := data.fst'.snd'.snd'
  let take := bool_or' (contains seen v) (bool_and' (bool_not.comp (contains border v)) (contains data.snd' v))
  have pull := filterWithInput
    (test := fun (d : Query × Names) v => d.1.2.2.contains v || (!d.1.2.1.contains v && d.2.contains v))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst Q Ns).fst') take
  exact pull.comp' (id'.prod neighbours)

theorem flood_poly (k : Nat) :
    ComputableInPolyTime (fun q : CNF Nat × (Names × Nat) => flood k q.1 q.2.1 q.2.2) Seed Ns := by
  let raw := fst C (encPair Ns N)
  let q := snd C (encPair Ns N)
  induction k with
  | zero => exact cons' q.snd' (const [])
  | succ k ih =>
    have run := grow_poly.comp' (raw.prod (q.fst'.prod ih))
    exact run.of_enc_eq fun p => congrArg Ns (Function.iterate_succ_apply' (grow p.1 p.2.1) k [p.2.2])

private theorem slice_row_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => p.2.filter (fun l => p.1.contains l.1)) (encPair Ns R) R :=
  filterWithInput (test := fun p l => p.1.contains l.1) (snd Ns R)
    (contains (fst (encPair Ns R) L).fst' (snd (encPair Ns R) L).fst')

theorem trim_poly : ComputableInPolyTime (fun p : CNF Nat × Names => trim p.1 p.2) Both C := by
  let row := fst Both R
  exact mapWithInput (f := fun p r => r.filter fun l => p.2.contains l.1)
    TwoTerminal.localRows_poly (slice_row_poly.comp (row.snd'.prod (snd Both R)))

private theorem borders_only_poly :
    ComputableInPolyTime (fun q : Region × Clause Nat =>
      q.2.all (fun l => q.1.2.contains l.1 || q.1.1.contains l.1)) (encPair Reg R) B := by
  let arg := encPair Reg R
  let region := (fst arg L).fst'
  let name := (snd arg L).fst'
  exact allWithInput (snd Reg R)
    (bool_or' (contains region.snd' name) (contains region.fst' name))

theorem layout_poly (k : Nat) : ComputableInPolyTime (fun q : Query => layout k q.1 q.2.1 q.2.2) Q B := by
  let info := snd C Reg
  let inside := info.snd'
  let rejects := bool_not.comp ((listIsEmpty' N).comp inside)
  let counted := unary_le' ((length_list N).comp inside) (const k)
  let clean := allWithInput (test := fun (q : Query) v => !q.2.1.contains v) inside
    (bool_not.comp (contains (fst Q N).snd'.fst' (snd Q N)))
  let near := TwoTerminal.localRows_poly.comp ((fst C Reg).prod inside)
  let checked := allWithInput (test := fun (q : Query) r => r.all (fun l => q.2.2.contains l.1 || q.2.1.contains l.1))
    near (borders_only_poly.comp ((fst Q R).snd'.prod (snd Q R)))
  exact bool_and' (bool_and' (bool_and' rejects counted) clean) checked

theorem passes_poly (k : Nat) : ComputableInPolyTime (fun q : Query => passes k q.1 q.2.1 q.2.2) Q B := by
  let localBody := trim_poly.comp ((fst C Reg).prod (snd C Reg).snd')
  let check := bool_not.comp ((Probe.scan_poly k).comp localBody)
  apply ((layout_poly k).ite check (const false)).of_enc_eq
  intro q
  cases h : layout k q.1 q.2.1 q.2.2 <;> simp [passes,h,Function.comp_apply]

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun q : CNF Nat × (Names × Nat) => offer k q.1 q.2.1 q.2.2) Seed Ns := by
  let found := flood_poly k
  let input := (fst C (encPair Ns N)).prod ((snd C (encPair Ns N)).fst'.prod found)
  have checked := (passes_poly k).ite (snd C Reg).snd' (const [])
  exact checked.comp input

attribute [local irreducible] offer in
private theorem at_border_poly (k : Nat) :
    ComputableInPolyTime (fun q : CNF Nat × Names => atBorder k q.1 q.2) Both (encList Ns) := by
  unfold atBorder
  let q := fst Both N
  have pack : ComputableInPolyTime (fun p : (CNF Nat × Names) × Nat => (p.1.1,(p.1.2,p.2)))
      (encPair Both N) Seed := q.fst'.prod (q.snd'.prod (snd Both N))
  exact mapWithInput (f := fun (p : CNF Nat × Names) (s : Nat) => offer k p.1 p.2 s)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C Ns))
    ((offer_poly k).comp pack)

attribute [local irreducible] atBorder in
theorem regions_poly (p k : Nat) : ComputableInPolyTime (regions p k) C (encList Ns) := by
  unfold regions
  exact flatMapWithInput (f := atBorder k) ((lists_poly N p).comp (CNF.computableInPolyTime_distinctVars N))
    (at_border_poly k)

attribute [local irreducible] regions TwoTerminal.outsideRows in
theorem prepare_poly (p k : Nat) : ComputableInPolyTime (prepare p k) C C := by
  unfold prepare removed
  exact TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp (regions_poly p k)))

def attempt (p k : Nat) (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then attemptFinish (prepare p k f) else some false

theorem attempt_exact {p k : Nat} {f : CNF Nat} {b : Bool} (hit : attempt p k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · rw [attempt,ite_eq_left narrow] at hit
    have width := (width_iff _).mp narrow
    have after : ∀ r ∈ prepare p k f,r.length ≤ 3 := fun r hr => width r ((prepare_sublist p k f).subset hr)
    exact (attempt_finish_exact hit).trans
      ((and_iff_right after).trans ((prepare_sat p k f).trans (and_iff_right width).symm))
  · rw [attempt,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun no => Bool.noConfusion no,fun yes => (narrow ((width_iff _).mpr yes.1)).elim⟩

attribute [local irreducible] attemptFinish prepare in
theorem attempt_poly (p k : Nat) : ComputableInPolyTime (attempt p k) C (encOption B) := by
  unfold attempt
  exact width_poly.ite
    (ComputableInPolyTime.comp (f := attemptFinish) (g := prepare p k) attempt_finish_poly (prepare_poly p k))
    (const (some false))

private theorem borders_count {α : Type} (pool : List α) (p : Nat) :
    (PairProjectionSupport.lists p pool).length ≤ (pool.length+1)^p := by
  induction p with
  | zero => simp [PairProjectionSupport.lists]
  | succ p ih =>
    have recurrence : (PairProjectionSupport.lists (p+1) pool).length =
        1 + pool.length * (PairProjectionSupport.lists p pool).length := by
      simp [PairProjectionSupport.lists,List.length_flatMap,List.map_const',List.sum_replicate,Nat.add_comm]
    rw [recurrence,Nat.pow_succ]
    have one : 1 ≤ (pool.length+1)^p := Nat.pow_pos (Nat.succ_pos _)
    calc
      1 + pool.length*(PairProjectionSupport.lists p pool).length ≤
          (pool.length+1)^p + pool.length*(pool.length+1)^p :=
        Nat.add_le_add one (Nat.mul_le_mul_left _ ih)
      _ = (pool.length+1)^p * (pool.length+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm pool.length]; omega

theorem proposal_bound (p k : Nat) (f : CNF Nat) :
    (regions p k f).length ≤ (f.numVars+1)^p * f.numVars := by
  have exactly : (regions p k f).length =
      (PairProjectionSupport.lists p f.distinctVars).length * f.distinctVars.length := by
    simp [regions,atBorder,List.length_flatMap,List.map_const',List.sum_replicate,Nat.mul_comm]
  rw [exactly,← CNF.length_distinctVars]
  exact Nat.mul_le_mul_right _ (borders_count _ p)

end CanonicalResidual.SemanticSupport.PrivateWitness
