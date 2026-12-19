import ResidualProbeSharedSeedPairPendantReduction

/-! Include recognition, the shared local table, and closure in the bit-time bound. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Pivot (drop)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint
open Neighborhood.Crown (incident)

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Tables := encList Ns
private abbrev P := encPair Es U
private abbrev PacketOpt := encOption P
private abbrev Side := encPair Es Ns
private abbrev Cut := encPair (encPair Es N) Ns
private abbrev Raw := encPair (encPair Es N) N
private abbrev Query := encPair Es E
private abbrev Local := encPair Side Tables
private abbrev O := encOption U

set_option maxHeartbeats 300000

theorem hits_poly : ComputableInPolyTime (fun p : Edges × List Nat => hits p.1 p.2) Side B := by
  let xs := (fst Side E).snd'
  let e := snd Side E
  exact allWithInput (test := fun (p : Edges × List Nat) e => p.2.contains e.1 || p.2.contains e.2)
    (fst Es Ns) (bool_or' (contains xs e.fst') (contains xs e.snd'))

private theorem expand_poly : ComputableInPolyTime (fun p : Nat × List (List Nat) =>
    p.2 ++ p.2.map (p.1 :: ·)) (encPair N Tables) Tables := by
  let i := encPair N Tables
  let row := snd i Ns
  have withHead := mapWithInput (f := fun (p : Nat × List (List Nat)) r => p.1 :: r)
    (snd N Tables) (cons' (fst i Ns).fst' row)
  exact (listAppend Ns).comp ((snd N Tables).prod withHead)

theorem alternatives_poly (k : Nat) : ComputableInPolyTime (alternatives k) Ns Tables := by
  induction k with
  | zero => exact const ([[]] : List (List Nat))
  | succ k ih =>
    let v := listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 0) (0 : Nat)
    let rest := ih.comp (listTail N)
    let combined := expand_poly.comp (v.prod rest)
    exact ((listIsEmpty' N).ite (const ([[]] : List (List Nat))) combined).of_enc_eq (fun xs => by
      cases xs <;> simp [alternatives,List.getD,Function.comp_apply])

theorem alternatives_bound {xs : List Nat} (fit : xs.length ≤ 6) :
    (alternatives 6 xs).length ≤ 64 := by
  rw [alternatives_complete fit,List.length_sublists']
  exact Nat.pow_le_pow_right (by decide : 0 < 2) fit

private theorem feasible_table_poly : ComputableInPolyTime
    (fun p : ((Edges × List Nat) × List (List Nat)) × Nat => feasibleTable p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair Local U) B := by
  let main := encPair Local U
  let p := fst main Ns
  let t := snd main Ns
  let g := p.fst'.fst'.fst'
  let fixed := p.fst'.fst'.snd'
  let budget := p.snd'
  let all := (listAppend N).comp (fixed.prod t)
  let hit := hits_poly.comp (g.prod all)
  let small := unary_le' ((length_list N).comp t) budget
  exact anyWithInput (test := fun (p : ((Edges × List Nat) × List (List Nat)) × Nat) t =>
      decide (t.length ≤ p.2) && hits p.1.1.1 (p.1.1.2 ++ t))
    (fst Local U).snd' (bool_and' small hit)

theorem cost_table_poly : ComputableInPolyTime
    (fun p : (Edges × List Nat) × List (List Nat) => costTable p.1.1 p.1.2 p.2) Local O :=
  findWithInput (test := fun (p : (Edges × List Nat) × List (List Nat)) n => feasibleTable p.1.1 p.1.2 p.2 n)
    (const (encOut := encList U) (List.range 7)) feasible_table_poly

private theorem incident_poly : ComputableInPolyTime (fun p : Edges × List Nat => incident p.1 p.2) Side Es := by
  let xs := (fst Side E).snd'
  let e := snd Side E
  exact filterWithInput (test := fun (p : Edges × List Nat) e => p.2.contains e.1 || p.2.contains e.2)
    (fst Es Ns) (bool_or' (contains xs e.fst') (contains xs e.snd'))

theorem profile_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × List Nat => profile p.1.1 p.1.2 p.2) Cut (encPair O O) := by
  let source := fst (encPair Es N) Ns
  let xs := snd (encPair Es N) Ns
  let part := incident_poly.comp (source.fst'.prod xs)
  let inputs := encPair (encPair Es N) Tables
  let fstPart := fst (encPair Es N) Tables
  let shared := fstPart.fst'
  let table := snd (encPair Es N) Tables
  let chosen := cons' fstPart.snd' (const ([] : List Nat))
  let yes := cost_table_poly.comp ((shared.prod chosen).prod table)
  let no := cost_table_poly.comp ((shared.prod (const ([] : List Nat))).prod table)
  have both : ComputableInPolyTime
      (fun p : (Edges × Nat) × List (List Nat) => (costTable p.1.1 [p.1.2] p.2,costTable p.1.1 [] p.2))
      inputs (encPair O O) := yes.prod no
  exact both.comp ((part.prod source.snd').prod ((alternatives_poly 6).comp xs))

theorem screen_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × List Nat => screen p.1.1 p.1.2 p.2) Cut B := by
  let source := fst (encPair Es N) Ns
  let xs := snd (encPair Es N) Ns
  let part := incident_poly.comp (source.fst'.prod xs)
  let p := fst Cut E
  let e := snd Cut E
  let names := p.snd'
  let root := p.fst'.snd'
  let first := bool_or' (contains names e.fst') (beq e.fst' root)
  let last := bool_or' (contains names e.snd') (beq e.snd' root)
  have whole := allWithInput (test := fun (p : (Edges × Nat) × List Nat) e =>
    (p.2.contains e.1 || e.1 == p.1.2) && (p.2.contains e.2 || e.2 == p.1.2)) part (bool_and' first last)
  have fit := unary_le' ((length_list N).comp xs) (const 6)
  have absent := bool_not.comp (contains xs source.snd')
  exact (bool_and' fit (bool_and' absent whole)).of_enc_eq (fun _ => rfl)

private abbrev PairCosts := encPair U U
private abbrev Combine := encPair Cut PairCosts

theorem combine_poly : ComputableInPolyTime
    (fun p : ((Edges × Nat) × List Nat) × (Nat × Nat) => combine p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
    Combine PacketOpt := by
  let p := fst Cut PairCosts
  let c := snd Cut PairCosts
  let xs := p.snd'
  let forced := cons' p.fst'.snd' xs
  let withoutBlock := Components.drop_poly.comp (p.fst'.fst'.prod xs)
  let withoutRoot := Components.drop_poly.comp (p.fst'.fst'.prod forced)
  let charge := unary_add' c.fst' (const 1)
  let yes := (optionSome P).comp (withoutRoot.prod charge)
  let equal := (optionSome P).comp (withoutBlock.prod c.fst')
  have run := (unary_lt' c.fst' c.snd').ite yes ((beq c.fst' (const 0)).ite (const none) equal)
  exact run.of_enc_eq (fun p => by simp [combine,decide_eq_true_eq,beq_iff_eq])

theorem offer_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × List Nat => offer p.1.1 p.1.2 p.2) Cut PacketOpt := by
  let vals := encPair O O
  let data := encPair Cut vals
  let y := encPair data U
  let saved := fst data U
  let yes := snd data U
  let q := fst y U
  let no := snd y U
  have both := combine_poly.comp (((saved.fst').comp q).prod ((yes.comp q).prod no))
  have right := optionElimWithInput
    (body := fun (p : (((Edges × Nat) × List Nat) × (Option Nat × Option Nat)) × Nat) b =>
      combine p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 b)
    (saved.snd'.snd') (const none) both
  have after := optionElimWithInput
    (body := fun (p : ((Edges × Nat) × List Nat) × (Option Nat × Option Nat)) a =>
      p.2.2.elim none (combine p.1.1.1 p.1.1.2 p.1.2 a))
    (snd Cut vals).fst' (const none) right
  exact (screen_poly.ite (after.comp (id'.prod profile_poly)) (const none)).of_enc_eq
    (fun p => by simp [offer,Function.comp_apply])

private theorem adjacent_poly : ComputableInPolyTime
    (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2) Query B := by
  let g := fst Es E
  let uv := snd Es E
  exact bool_or' (contains g uv) (contains g (uv.snd'.prod uv.fst'))

theorem grow_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × List Nat => grow p.1.1 p.1.2 p.2) Cut Ns := by
  let source := fst (encPair Es N) Ns
  let test := encPair Cut N
  let p := fst Cut N
  let v := snd Cut N
  let item := snd test N
  let hold := fst test N
  let arcs := adjacent_poly.comp (hold.fst'.fst'.fst'.prod (hold.snd'.prod item))
  have near := anyWithInput (test := fun (p : ((Edges × Nat) × List Nat) × Nat) w => adjacent p.1.1.1 p.2 w)
    p.snd' arcs
  let inList := contains p.snd' v
  let outside := ComputableInPolyTime.bne v p.fst'.snd'
  exact filterWithInput
    (test := fun (p : (Edges × Nat) × List Nat) v =>
      (v != p.1.2) && (p.2.contains v || p.2.any (adjacent p.1.1 v)))
    (vertices_poly.comp source.fst') (bool_and' outside (bool_or' inList near))

theorem region_poly : ComputableInPolyTime (fun p : (Edges × Nat) × Nat => region p.1.1 p.1.2 p.2)
    Raw Ns := by
  have iterate (k : Nat) : ComputableInPolyTime
      (fun p : (Edges × Nat) × Nat => (grow p.1.1 p.1.2)^[k] [p.2]) Raw Ns := by
    induction k with
    | zero => exact cons' (snd (encPair Es N) N) (const ([] : List Nat))
    | succ k ih =>
      exact (grow_poly.comp ((fst (encPair Es N) N).prod ih)).of_enc_eq
        (fun _ => by rw [iterate_succ_apply']; rfl)
  exact iterate 5

theorem probe_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => probe p.1 p.2) Query PacketOpt := by
  let pair := snd Es E
  let root := (fst Es E).prod pair.fst'
  let xs := region_poly.comp (root.prod pair.snd')
  exact offer_poly.comp (root.prod xs)

theorem oriented_poly : ComputableInPolyTime oriented Es Es := by
  let e := snd Es E
  have options : ComputableInPolyTime
      (fun p : Edges × (Nat × Nat) => [p.2,(p.2.2,p.2.1)]) Query Es :=
    cons' e (cons' (e.snd'.prod e.fst') (const ([] : Edges)))
  have run := flatMapWithInput (f := fun (_ : Edges) (edge : Nat × Nat) => [edge,(edge.2,edge.1)])
    (id' (encIn := Es)) options
  exact run.of_enc_eq (fun _ => rfl)

attribute [local irreducible] oriented probe

theorem pick_poly : ComputableInPolyTime pick Es (encOption E) :=
  findWithInput (test := fun (g : Edges) e => (probe g e).isSome) oriented_poly (optionIsSome probe_poly)

theorem extra_poly : ComputableInPolyTime extra Es PacketOpt :=
  optionElimWithInput (body := probe) pick_poly (const none) probe_poly

theorem simplify_poly : ComputableInPolyTime simplify Es PacketOpt := by
  have run := optionElimWithInput (body := fun (_ : Edges) q => some q) extra_poly
    DoubleCover.Tie.simplify_poly ((optionSome P).comp (snd Es P))
  exact run.of_enc_eq (fun g => by cases h : extra g <;> simp [simplify,h])

theorem close_poly : ComputableInPolyTime close Es P := Neighborhood.run_poly simplify_poly simplify_valid

theorem compact_poly : ComputableInPolyTime compact (encPair Es N) (encOption (encPair Es N)) := by
  let result := fst P N
  let budget := snd P N
  let charge := unary_to_binary.comp result.snd'
  let allowed := binary_le' charge budget
  let leftover := binary_sub' budget charge
  let someQuery := (optionSome (encPair Es N)).comp (result.fst'.prod leftover)
  have run := (allowed.ite someQuery (const none)).comp ((close_poly.comp (fst Es N)).prod (snd Es N))
  exact run.of_enc_eq (fun q => by simp [compact,Function.comp_apply])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant
