import ResidualSameScopePairBoundarySolve
import ResidualSameScopeBinaryBoundaryNative

namespace CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 11000
set_option maxHeartbeats 4500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev W := encList B
private abbrev WS := encList W
private abbrev O := encPair V W
private abbrev OO := encPair O O
private abbrev T := encPair V WS
private abbrev TS := encList T
private abbrev P := encPair T T
private abbrev I := encPair TS P
private abbrev VP := encPair V P
private abbrev S := encPair VP W
private abbrev A := encPair S W
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Out := encOption B

theorem agrees_poly : ComputableInPolyTime (fun q : On × On => agrees q.1 q.2) OO B := by
  let args := fst OO N
  let v := snd OO N
  let absent := bool_not.comp (contains args.snd'.fst' v)
  let left := value_poly.comp (args.fst'.prod v)
  let right := value_poly.comp (args.snd'.prod v)
  exact allWithInput
    (test := fun (q : On × On) v =>
      !(q.2.1.contains v) || (value q.1.1 q.1.2 v == value q.2.1 q.2.2 v))
    (fst O O).fst' (bool_or' absent (beq left right))

theorem supports_poly :
    ComputableInPolyTime (fun q : (Names × Pair) × List Bool => supports q.1.1 q.1.2 q.2) S B := by
  let query := fst A W
  let base := query.fst'
  let pair := base.fst'.snd'
  let onSide := base.fst'.fst'.prod base.snd'
  let left := pair.fst'.fst'.prod query.snd'
  let right := pair.snd'.fst'.prod (snd A W)
  let lr := agrees_poly.comp (left.prod right)
  let sl := agrees_poly.comp (onSide.prod left)
  let sr := agrees_poly.comp (onSide.prod right)
  let inner := anyWithInput
    (test := fun (q : ((Names × Pair) × List Bool) × List Bool) (b : List Bool) =>
      agrees (q.1.1.2.1.1,q.2) (q.1.1.2.2.1,b) &&
      agrees (q.1.1.1,q.1.2) (q.1.1.2.1.1,q.2) &&
      agrees (q.1.1.1,q.1.2) (q.1.1.2.2.1,b))
    (fst S W).fst'.snd'.snd'.snd' (bool_and' (bool_and' lr sl) sr)
  exact anyWithInput (test := fun (q : (Names × Pair) × List Bool) (a : List Bool) =>
    q.1.2.2.2.any fun b => agrees (q.1.2.1.1,a) (q.1.2.2.1,b) &&
      agrees (q.1.1,q.2) (q.1.2.1.1,a) && agrees (q.1.1,q.2) (q.1.2.2.1,b))
    (fst VP W).snd'.fst'.snd' inner

theorem joint_poly : ComputableInPolyTime (fun q : Names × Pair => joint q.1 q.2) VP T :=
  (fst V P).prod (filterWithInput (test := fun (q : Names × Pair) w => supports q.1 q.2 w)
    (const words) supports_poly)

theorem rest_poly : ComputableInPolyTime (fun q : Tables × Pair => rest q.1 q.2) I TS := by
  let pair := snd TS P
  let first := Leaf.strip_poly.comp ((fst TS P).prod pair.fst')
  exact Leaf.strip_poly.comp (first.prod pair.snd')

theorem boundary_poly : ComputableInPolyTime (fun q : Tables × Pair => boundary q.1 q.2) I V := by
  let pair := snd TS P
  let domain := (AutarkyProfile.dedup_poly N).comp (listAppend' pair.fst'.fst' pair.snd'.fst')
  let ask := Boundary.shared_poly.comp ((fst I N).fst'.prod (snd I N))
  exact filterWithInput (test := fun (q : Tables × Pair) v => Boundary.shared q.1 v) domain ask

theorem privateOverlap_poly :
    ComputableInPolyTime (fun q : Tables × Pair => privateOverlap q.1 q.2) I B := by
  let q := fst I N
  let v := snd I N
  let common := contains q.snd'.snd'.fst' v
  let outer := Boundary.shared_poly.comp (q.fst'.prod v)
  exact anyWithInput
    (test := fun (q : Tables × Pair) v => q.2.2.1.contains v && !(Boundary.shared q.1 v))
    (snd TS P).fst'.fst' (bool_and' common (bool_not.comp outer))

theorem eligible_poly : ComputableInPolyTime (fun q : Tables × Pair => eligible q.1 q.2) I B := by
  let pair := snd TS P
  let distinct := bool_not.comp (beq pair.fst' pair.snd')
  let entry := rest_poly.prod pair
  let common := privateOverlap_poly.comp entry
  let narrow := unary_le' ((length_list N).comp (boundary_poly.comp entry)) (const 3)
  exact bool_and' (bool_and' distinct common) narrow

theorem pairs_poly : ComputableInPolyTime pairs TS (encList P) := by
  let I := encPair TS T
  let inner := mapWithInput (f := fun (q : Tables × Table) r => (q.2,r))
    (fst TS T) ((fst I T).snd'.prod (snd I T))
  exact flatMapWithInput (f := fun (ts : Tables) l => ts.map fun r => (l,r))
    (id' (encIn := TS)) inner

theorem pick_poly : ComputableInPolyTime pick TS (encOption P) :=
  findWithInput (test := eligible) pairs_poly eligible_poly

theorem replace_poly : ComputableInPolyTime (fun q : Tables × Pair => replace q.1 q.2) I TS := by
  let pair := snd TS P
  let side := boundary_poly.comp (rest_poly.prod pair)
  exact cons' (joint_poly.comp (side.prod pair)) rest_poly

theorem advance_poly : ComputableInPolyTime advance TS TS :=
  optionElimWithInput (body := fun (ts : Tables) p => replace ts p) pick_poly id' replace_poly

private theorem table_bits (rs : Tables) (p : Pair) :
    (T (joint (boundary rs p) p)).length ≤ (T p.1).length + (T p.2).length + 152 := by
  have sub : (boundary rs p).Sublist (p.1.1 ++ p.2.1) :=
    List.filter_sublist.trans (List.dedup_sublist _)
  have scopeBits : (V (boundary rs p)).length ≤ (V p.1.1).length + (V p.2.1).length := by
    simpa only [V,encList_append,List.length_append] using length_encList_sublist N sub
  have localBits : (WS (words.filter (supports (boundary rs p) p))).length ≤ 152 := by
    exact (length_encList_sublist W List.filter_sublist).trans (by decide +kernel)
  simp only [T,joint,length_encPair]
  omega

private theorem cons_bits (t : Table) (ts : Tables) :
    (TS (t :: ts)).length = 2 * (T t).length + 1 + (TS ts).length := by
  simp [TS,encList_cons,length_frame]

private theorem strip_saves {ts : Tables} {t : Table} (used : t ∈ ts) :
    (TS (Leaf.strip ts t)).length + (2 * (T t).length + 1) ≤ (TS ts).length := by
  induction ts with
  | nil => simp at used
  | cons u us ih =>
    by_cases eq : u = t
    · subst u
      have h : Leaf.strip (t :: us) t = Leaf.strip us t := by simp [Leaf.strip]
      have keep : (TS (Leaf.strip us t)).length ≤ (TS us).length :=
        length_encList_sublist T (Leaf.strip_sublist us t)
      rw [h,cons_bits]
      omega
    · have h : Leaf.strip (u :: us) t = u :: Leaf.strip us t := by simp [Leaf.strip,eq]
      have below := ih ((List.mem_cons.mp used).resolve_left (Ne.symm eq))
      rw [h,cons_bits,cons_bits]
      omega

theorem advance_bits_with_table_count (ts : Tables) :
    (TS (advance ts)).length + 304 * (advance ts).length ≤ (TS ts).length + 304 * ts.length := by
  cases hit : pick ts with
  | none => simp [advance,hit]
  | some p =>
    have spec := pick_exact hit
    have first := strip_saves spec.1
    have onLeft : p.2 ∈ Leaf.strip ts p.1 :=
      List.mem_filter.mpr ⟨spec.2.1,by simpa using spec.2.2.1.symm⟩
    have second : (TS (rest ts p)).length + (2 * (T p.2).length + 1) ≤
        (TS (Leaf.strip ts p.1)).length := strip_saves onLeft
    have projected := table_bits (rest ts p) p
    have fewer := advance_progress hit
    have bytes : (TS (advance ts)).length ≤ (TS ts).length + 304 := by
      rw [advance,hit]
      change (TS (joint (boundary (rest ts p) p) p :: rest ts p)).length ≤ _
      rw [cons_bits]
      omega
    omega

theorem rounds_bits (ts : Tables) (n : Nat) : (TS (advance^[n] ts)).length ≤ 305 * (TS ts).length := by
  have all (i : Nat) :
      (TS (advance^[i] ts)).length + 304 * (advance^[i] ts).length ≤
        (TS ts).length + 304 * ts.length := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (advance_bits_with_table_count _).trans ih
  have base : ts.length ≤ (TS ts).length := length_le_length_encList T ts
  have h := all n
  omega

theorem reduce_poly : ComputableInPolyTime reduce TS TS := by
  have bound : Cslib.PolynomiallyBounded (fun n : Nat => 305 * n) := by fun_prop
  exact iterate (length_list T) id' advance_poly
    (PolyBounded.of_polynomiallyBounded (fun ts : Tables => (TS ts).length) bound)
    (fun ts n _ => rounds_bits ts n)

attribute [local irreducible] reduce Boundary.solvePrepared solvePrepared in
theorem solvePrepared_poly : ComputableInPolyTime solvePrepared TS Out := by
  let first := Boundary.solvePrepared_poly.comp reduce_poly
  let yes := (optionSome B).comp (snd TS B)
  let entry := optionElimWithInput (body := fun (_ : Tables) v => some v)
    first Boundary.solvePrepared_poly yes
  apply entry.of_enc_eq
  intro ts
  simp only [solvePrepared,Function.comp_apply]
  cases Boundary.solvePrepared (reduce ts) <;> rfl

theorem run_poly : ComputableInPolyTime run C Out := by
  let checked := allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3))
    (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 3))
  exact checked.ite (solvePrepared_poly.comp tables_poly) (const none)

theorem runRecovered_poly : ComputableInPolyTime runRecovered C Out := by
  let ask := run_poly.comp (snd C C)
  exact (optionElimWithInput (body := fun (_ : CNF Nat) f => run f)
    SinglePivotSemantic.recover_poly (const none) ask).of_enc_eq (fun g => by
      simp only [runRecovered]
      cases SinglePivotSemantic.recover g <;> rfl)

end CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary

