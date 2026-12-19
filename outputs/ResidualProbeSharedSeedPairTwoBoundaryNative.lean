import ResidualProbeSharedSeedPairTwoBoundarySearch

/-! Account for the boundary scan, shared local table, and replacement in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Function
open Pivot (drop)
open Leaves.Closure (Packet)
open Leaves.Closure.Joint.Neighborhood.Crown (incident)

enc_structure encCosts : Costs where
  neither : encUnary,
  left : encUnary,
  right : encUnary,
  both : encUnary

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Tables := encList Ns
private abbrev Side := encPair Es Ns
private abbrev Cut := encPair (encPair Es E) Ns
private abbrev Data := encPair Cut encCosts
private abbrev P := encPair Es U
private abbrev O := encOption P
private abbrev C := encPair E N
private abbrev Cs := encList C
private abbrev Query := encPair Es N

set_option maxHeartbeats 450000

private theorem incident_poly : ComputableInPolyTime
    (fun p : Edges × List Nat => incident p.1 p.2) Side Es := by
  let names := (fst Side E).snd'
  let e := snd Side E
  exact filterWithInput (test := fun (p : Edges × List Nat) e => p.2.contains e.1 || p.2.contains e.2)
    (fst Es Ns) (bool_or' (contains names e.fst') (contains names e.snd'))

theorem profile_poly : ComputableInPolyTime
    (fun p : (Edges × (Nat × Nat)) × List Nat => profile p.1.1 p.1.2.1 p.1.2.2 p.2) Cut encCosts := by
  let p := fst (encPair Es E) Ns
  let xs := snd (encPair Es E) Ns
  let part := incident_poly.comp (p.fst'.prod xs)
  let shared := (part.prod p.snd').prod ((Pendant.alternatives_poly 6).comp xs)
  let input := encPair (encPair Es E) Tables
  let q := fst (encPair Es E) Tables
  let rows := q.fst'
  let names := q.snd'
  let table := snd (encPair Es E) Tables
  let empty := const (encIn := input) (encOut := Ns) ([] : List Nat)
  let u := cons' names.fst' empty
  let v := cons' names.snd' empty
  let uv := cons' names.fst' v
  let read := fun {f : (Edges × (Nat × Nat)) × List (List Nat) → List Nat}
      (hf : ComputableInPolyTime f input Ns) =>
    optionGetDWithInput (Pendant.cost_table_poly.comp ((rows.prod hf).prod table)) (const 0)
  exact (encCosts_mk_polyTime (read empty) (read u) (read v) (read uv)).comp shared

private theorem replacement_links_poly : ComputableInPolyTime
    (fun p : ((Edges × (Nat × Nat)) × List Nat) × Costs =>
      links (mode p.2) p.1.1.2.1 p.1.1.2.2 (p.1.2.headD 0)) Data Es := by
  let cut := fst Cut encCosts
  let t := snd Cut encCosts
  let u := cut.fst'.snd'.fst'
  let v := cut.fst'.snd'.snd'
  have index := listGetDWithInput cut.snd' (const (encOut := U) 0) (0 : Nat)
  have w : ComputableInPolyTime
      (fun p : ((Edges × (Nat × Nat)) × List Nat) × Costs => p.1.2.headD 0) Data N :=
    index.of_enc_eq (fun _ => congrArg N List.headD_eq_getD)
  let rows := const (encIn := Data) (encOut := Es) ([] : Edges)
  let free := rows
  let edge := cons' (u.prod v) rows
  let left := cons' (u.prod u) rows
  let right := cons' (v.prod v) rows
  let both := cons' (u.prod u) right
  let common := cons' (u.prod w) (cons' (v.prod w) rows)
  let base := encCosts_both_polyTime t
  let leftCheap := unary_le' (encCosts_left_polyTime t) base
  let rightCheap := unary_le' (encCosts_right_polyTime t) base
  let neither := encCosts_neither_polyTime t
  let noneCheap := unary_le' neither base
  let jointCheap := unary_le' neither (unary_add' base (const 1))
  have run := rightCheap.ite (leftCheap.ite (noneCheap.ite free edge) right)
    (leftCheap.ite left (jointCheap.ite common both))
  exact run.of_enc_eq (fun q => by
    by_cases h : q.2.right ≤ q.2.both <;> by_cases j : q.2.left ≤ q.2.both <;>
      by_cases k : q.2.neither ≤ q.2.both <;> by_cases l : q.2.neither ≤ q.2.both+1 <;>
      simp [mode,links,h,j,k,l])

attribute [local irreducible] profile mode links

theorem rewrite_poly : ComputableInPolyTime
    (fun p : (Edges × (Nat × Nat)) × List Nat => rewrite p.1.1 p.1.2.1 p.1.2.2 p.2) Cut P := by
  let input := fst Cut encCosts
  let outside := Components.drop_poly.comp (input.fst'.fst'.prod input.snd')
  let rows := (listAppend E).comp (outside.prod replacement_links_poly)
  let cost := encCosts_both_polyTime (snd Cut encCosts)
  have run := (rows.prod cost).comp ((id' (encIn := Cut)).prod profile_poly)
  exact run.of_enc_eq (fun _ => by simp [rewrite,replace,Function.comp_apply])

theorem screen_poly : ComputableInPolyTime
    (fun p : (Edges × (Nat × Nat)) × List Nat => screen p.1.1 p.1.2.1 p.1.2.2 p.2) Cut B := by
  let p := fst (encPair Es E) Ns
  let xs := snd (encPair Es E) Ns
  let us := p.snd'
  let size := (length_list N).comp xs
  let atLeast := unary_le' (const (encIn := Cut) 2) size
  let fit := unary_le' size (const 6)
  let different := ComputableInPolyTime.bne us.fst' us.snd'
  let leftOutside := bool_not.comp (contains xs us.fst')
  let rightOutside := bool_not.comp (contains xs us.snd')
  let part := incident_poly.comp (p.fst'.prod xs)
  let data := fst Cut E
  let names := data.snd'
  let boundary := data.fst'.snd'
  let e := snd Cut E
  let a := bool_or' (bool_or' (contains names e.fst') (beq e.fst' boundary.fst')) (beq e.fst' boundary.snd')
  let b := bool_or' (bool_or' (contains names e.snd') (beq e.snd' boundary.fst')) (beq e.snd' boundary.snd')
  have scope := allWithInput (test := fun (p : (Edges × (Nat × Nat)) × List Nat) e =>
    (p.2.contains e.1 || e.1 == p.1.2.1 || e.1 == p.1.2.2) &&
    (p.2.contains e.2 || e.2 == p.1.2.1 || e.2 == p.1.2.2)) part (bool_and' a b)
  exact bool_and' atLeast (bool_and' fit (bool_and' different
    (bool_and' leftOutside (bool_and' rightOutside scope))))

theorem offer_poly : ComputableInPolyTime
    (fun p : (Edges × (Nat × Nat)) × List Nat => offer p.1.1 p.1.2.1 p.1.2.2 p.2) Cut O :=
  screen_poly.ite ((optionSome P).comp rewrite_poly) (const none)

theorem grow_poly : ComputableInPolyTime
    (fun p : (Edges × (Nat × Nat)) × List Nat => grow p.1.1 p.1.2.1 p.1.2.2 p.2) Cut Ns := by
  let boundary := fst (encPair Es E) Ns
  let before := Pendant.grow_poly.comp ((boundary.fst'.prod boundary.snd'.fst').prod (snd (encPair Es E) Ns))
  let excluded := (fst Cut N).fst'.snd'.snd'
  let name := snd Cut N
  exact filterWithInput (test := fun (p : (Edges × (Nat × Nat)) × List Nat) v => v != p.1.2.2)
    before (ComputableInPolyTime.bne name excluded)

theorem region_poly : ComputableInPolyTime (fun p : Edges × Candidate => region p.1 p.2)
    (encPair Es C) Ns := by
  let input := encPair Es C
  let c := snd Es C
  let g := fst Es C
  let u := c.fst'.fst'
  let v := c.snd'
  let frame := g.prod (u.prod v)
  have loop (k : Nat) : ComputableInPolyTime
      (fun p : Edges × Candidate => (grow p.1 p.2.1.1 p.2.2)^[k] [p.2.1.2]) input Ns := by
    induction k with
    | zero => exact cons' c.fst'.snd' (const ([] : List Nat))
    | succ k ih =>
      refine (grow_poly.comp (frame.prod ih)).of_enc_eq ?_
      intro p
      rw [iterate_succ_apply']
      rfl
  exact loop 5

theorem candidates_poly : ComputableInPolyTime candidates Es Cs := by
  let cached := encPair Es Ns
  let ed := snd cached E
  let names := (fst cached E).snd'
  let p := fst (encPair cached E) N
  let v := snd (encPair cached E) N
  have block := mapWithInput (f := fun (p : (Edges × List Nat) × (Nat × Nat)) v => (p.2,v))
    names (p.snd'.prod v)
  have all := flatMapWithInput (f := fun (p : Edges × List Nat) e => p.2.map (e, ·))
    (fst Es Ns) block
  exact all.comp (Pendant.oriented_poly.prod vertices_poly)

theorem probe_poly : ComputableInPolyTime (fun p : Edges × Candidate => probe p.1 p.2) (encPair Es C) O := by
  let c := snd Es C
  let sides := (fst Es C).prod (c.fst'.fst'.prod c.snd')
  exact offer_poly.comp (sides.prod region_poly)

attribute [local irreducible] candidates probe

theorem pick_poly : ComputableInPolyTime pick Es (encOption C) :=
  findWithInput (test := fun (g : Edges) q => (probe g q).isSome) candidates_poly (optionIsSome probe_poly)

theorem extra_poly : ComputableInPolyTime extra Es O :=
  optionElimWithInput (body := probe) pick_poly (const none) probe_poly

theorem apply_packet_poly : ComputableInPolyTime
    (fun p : (Edges × Nat) × Packet => applyPacket p.1 p.2) (encPair Query P) (encOption Query) := by
  let budget := (fst Query P).snd'
  let rewritten := snd Query P
  let cost := unary_to_binary.comp rewritten.snd'
  let enough := binary_le' cost budget
  let newBudget := binary_sub' budget cost
  have run := enough.ite ((optionSome Query).comp (rewritten.fst'.prod newBudget)) (const none)
  exact run.of_enc_eq (fun _ => by simp [applyPacket])

theorem compact_poly : ComputableInPolyTime compact Query (encOption Query) :=
  optionElimWithInput (body := applyPacket) (extra_poly.comp (fst Es N)) (optionSome Query) apply_packet_poly

theorem preprocess_poly : ComputableInPolyTime preprocess Query (encOption Query) :=
  optionElimWithInput (body := fun (_ : Edges × Nat) p => Pendant.compact p)
    compact_poly (const none) (Pendant.compact_poly.comp (snd Query Query))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary
