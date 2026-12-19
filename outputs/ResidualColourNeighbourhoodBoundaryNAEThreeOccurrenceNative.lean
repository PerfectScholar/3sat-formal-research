import ResidualColourNeighbourhoodBoundaryNAEThreeOccurrenceGuard
import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceNative

namespace CanonicalResidual.NAE.LowOccurrence.GuardedPairs

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 18500
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev Q := encPair C N
private abbrev O := encOption C

private theorem within_poly :
    ComputableInPolyTime (fun p : Formula × Formula => withinOccurrences p.1 p.2)
      (encPair C C) B := by
  let ctx := fst (encPair C C) N
  let x := snd (encPair C C) N
  let before := count_poly.comp (ctx.fst'.prod x)
  let after := count_poly.comp (ctx.snd'.prod x)
  exact allWithInput (test := fun (p : Formula × Formula) x =>
    decide (p.2.vars.count x ≤ p.1.vars.count x))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd C C)) (binary_le' after before)

private theorem triple_poly :
    ComputableInPolyTime
      (fun p : Formula × Nat => clean (fused p.2 (p.1.getD 0 []) (p.1.getD 1 [])) ++
        (clean (fused p.2 (p.1.getD 0 []) (p.1.getD 2 [])) ++
          clean (fused p.2 (p.1.getD 1 []) (p.1.getD 2 [])))) Q C := by
  let f := fst C N
  let v := snd C N
  let first := (row_at_poly 0).comp f
  let next := (row_at_poly 1).comp f
  let last := (row_at_poly 2).comp f
  let a := clean_poly.comp (fused_poly.comp (v.prod (first.prod next)))
  let b := clean_poly.comp (fused_poly.comp (v.prod (first.prod last)))
  let c := clean_poly.comp (fused_poly.comp (v.prod (next.prod last)))
  exact listAppend' a (listAppend' b c)

theorem summarize_poly :
    ComputableInPolyTime (fun p : Formula × Nat => summarize p.1 p.2) Q O := by
  let f := fst C N
  let size := (length_list_binary R).comp f
  let keep := within_poly.comp (f.prod triple_poly)
  let pass := (optionSome C).comp triple_poly
  refine ((beq size (const 3)).ite (keep.ite pass (const none)) replacement_poly).of_enc_eq ?_
  rintro ⟨f,v⟩
  rcases f with _ | ⟨r,_ | ⟨s,_ | ⟨t,_ | ⟨u,us⟩⟩⟩⟩ <;>
    simp [summarize,pairFusions,List.getD]

theorem offer_poly : ComputableInPolyTime (fun p : Formula × Nat => offer p.1 p.2) Q O := by
  let trying := summarize_poly.comp (hit_poly.prod (snd C N))
  let request := fst Q C
  let new := snd Q C
  let rest := rest_poly.comp request
  exact (optionElimWithInput (body := fun (p : Formula × Nat) summary => some (summary ++ restRows p.1 p.2))
    trying (const (encOut := O) none) ((optionSome C).comp (listAppend' new rest))).of_enc_eq
    (fun p => by
      cases h : summarize (hitRows p.1 p.2) p.2 <;> simp [offer,h])

private theorem locate_poly : ComputableInPolyTime locate C O :=
  findSome_poly (offer := offer) (CNF.computableInPolyTime_distinctVars N) offer_poly

private theorem step_poly : ComputableInPolyTime step C C := by
  let pick := optionElimWithInput (body := fun (_ : Formula) g => g) locate_poly
    (id' (encIn := C)) (snd C C)
  refine (small_row_poly.ite (id' (encIn := C)) pick).of_enc_eq ?_
  intro f
  by_cases stop : smallRow f = true
  · simp [step,stop]
  · cases h : locate f <;> simp [step,stop,h]

private def bill (x : Nat) : Nat := 2 * (L (x,false)).length + 1

private theorem row_bits (r : Row) : (R r).length = ((r.map Prod.fst).map bill).sum := by
  change (encList L r).length = _
  rw [length_encList,List.map_map]
  congr 2
  funext l
  obtain ⟨x,b⟩ := l
  cases b <;> simp [bill,encBool_apply]

private theorem formula_bits (f : Formula) :
    (C f).length = 2 * (f.vars.map bill).sum + f.length := by
  induction f with
  | nil => rfl
  | cons r rest ih =>
    change (encList R (r::rest)).length = _
    rw [encList_cons,List.length_append,length_frame,row_bits,vars_cons,List.map_append,List.sum_append]
    change 2 * ((r.map Prod.fst).map bill).sum + 1 + (C rest).length =
      2 * (((r.map Prod.fst).map bill).sum + (CNF.vars rest |>.map bill).sum) + (rest.length+1)
    rw [ih]
    omega

theorem encoded_nonincrease {f g : Formula} (rows : g.length ≤ f.length)
    (names : g.vars.Subperm f.vars) : (C g).length ≤ (C f).length := by
  obtain ⟨ordered,perm,sub⟩ := List.subperm_iff.mp names
  have sum : (g.vars.map bill).sum ≤ (f.vars.map bill).sum :=
    (List.Sublist.sum_le_sum (sub.map bill) (fun _ _ => Nat.zero_le _)).trans_eq (perm.map bill).sum_eq
  rw [formula_bits,formula_bits]
  omega

theorem close_poly : ComputableInPolyTime close C C := by
  let initial := normalize_poly
  let fuel : ComputableInPolyTime (fun f => (normalize f).vars.length) C U :=
    (length_list N).comp (vars_poly.comp initial)
  exact iterateWith (step := fun (_ : Formula) f => step f) (id' (encIn := C))
    fuel initial (step_poly.comp (snd C C)) initial.polyBounded_length (fun f i _ => by
      have valid := rounds_valid (normalize_distinct f) i
      exact encoded_nonincrease valid.rows valid.names)

#print axioms offer_poly
#print axioms encoded_nonincrease
#print axioms close_poly

end CanonicalResidual.NAE.LowOccurrence.GuardedPairs

