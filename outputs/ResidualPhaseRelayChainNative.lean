import ResidualPhaseRelayChainCoverage
import ResidualPhaseRelayUnionNative
import ResidualUniqueAutarky
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.ProjectionWidth.RelayChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryAffine (Lit)
open RelayUnion (Plan names boundary taut frame)
open SharedRelay (touches)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev A := encPair (encPair L L) R
private abbrev Q := encList A
private abbrev Ns := encList encNat
private abbrev Input := List Nat × Clause Nat
private abbrev EncSplit := encPair Ns R
private abbrev Query := CNF Nat × Plan
private abbrev Enc := encPair C Q

set_option maxHeartbeats 1500000

def splitStep (s : CNF Nat) (n : Nat) : CNF Nat :=
  match s with
  | (x :: y :: z :: w :: tail) :: out => ((n,false) :: z :: w :: tail) :: [x,y,(n,true)] :: out
  | _ => s

private theorem short_step (r : Clause Nat) (out : CNF Nat) (n : Nat) (short : r.length ≤ 3) :
    splitStep (r :: out) n = r :: out := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> try rfl
  change tail.length+1+1+1+1 ≤ 3 at short
  omega

theorem fold_split (ns : List Nat) (r : Clause Nat) (out : CNF Nat) :
    (ns.foldl splitStep (r :: out)).reverse = out.reverse ++ split ns r := by
  induction ns generalizing r out with
  | nil => simp [split]
  | cons n ns ih =>
    by_cases short : r.length ≤ 3
    · rw [List.foldl_cons,short_step r out n short,ih,split_small (n :: ns) r short,split_small ns r short]
    · rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,ls⟩⟩⟩⟩
      · exact (short (by simp)).elim
      · exact (short (by simp)).elim
      · exact (short (by simp)).elim
      · exact (short (by simp)).elim
      · rw [List.foldl_cons]
        change (ns.foldl splitStep (((n,false)::z::w::ls) :: [x,y,(n,true)] :: out)).reverse =
          out.reverse ++ ([x,y,(n,true)] :: split ns ((n,false)::z::w::ls))
        rw [ih,List.reverse_cons,List.append_assoc]
        rfl

private theorem splitStep_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => splitStep p.1 p.2) (encPair C encNat) C := by
  let source := fst C encNat
  let var := snd C encNat
  have active := (headD (encA := R) (encL := C) ([] : Clause Nat)).comp source
  have rest := (listTail L).comp active
  let read := headD (encA := L) (encL := R) ((0,false) : Lit)
  have x := read.comp active
  have y := read.comp rest
  have pos := var.prod (const true (encOut := encBool))
  have neg := var.prod (const false (encOut := encBool))
  have first := cons' x (cons' y (cons' pos (const [])))
  have tail := cons' neg ((listTail L).comp rest)
  have out := cons' tail (cons' first ((listTail R).comp source))
  have enough := unary_le' (const 4) ((length_list L).comp active)
  apply (enough.ite out source).of_enc_eq
  intro p
  rcases p with ⟨_ | ⟨r,rs⟩,n⟩
  · rfl
  · rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,ls⟩⟩⟩⟩ <;> rfl

private theorem auxiliary_bits (n : Nat) (b : Bool) :
    (L (n,b)).length = 2*(encNat n).length+2 := by
  change (encPair encNat encBool (n,b)).length = _
  rw [length_encPair]
  cases b <;> rfl

private theorem splitStep_growth (s : CNF Nat) (n : Nat) :
    (C (splitStep s n)).length ≤ (C s).length + (16*(encNat n).length+21) := by
  rcases s with _ | ⟨r,out⟩
  · simp [splitStep]
  · rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
    · simp [splitStep]
    · simp [splitStep]
    · simp [splitStep]
    · simp [splitStep]
    · let rest : Clause Nat := z :: w :: tail
      change (encList R (((n,false)::rest) :: [x,y,(n,true)] :: out)).length ≤
        (encList R ((x::y::rest)::out)).length + _
      simp only [R,encList_cons,List.length_append,length_frame,encList_nil,List.length_nil,auxiliary_bits]
      omega

private theorem splitFold_poly :
    ComputableInPolyTime (fun p : Input => p.1.foldl splitStep [p.2]) EncSplit C := by
  let start := cons' (snd Ns R) (const ([] : CNF Nat))
  let fields := fst (encPair EncSplit C) encNat
  let number := snd (encPair EncSplit C) encNat
  have step := splitStep_poly.comp (fields.snd'.prod number)
  apply foldlWithInput_of_bounded_growth
    (list := Prod.fst) (step := fun (_ : Input) => splitStep)
    (growth := fun p : Input => 16*(EncSplit p).length+21) start
  · exact ⟨fst Ns R,step,inferInstance,inferInstance⟩
  · refine ⟨((PolyBounded.const 16).mul PolyBounded.self).add (.const 21),?_⟩
    intro p cur n used
    have bitSize : (encNat n).length ≤ (EncSplit p).length :=
      (length_le_encList_of_mem encNat used).trans (length_le_encPair_left Ns R p)
    exact (splitStep_growth cur n).trans (Nat.add_le_add_left (by omega) _)

theorem split_poly :
    ComputableInPolyTime (fun p : Input => split p.1 p.2) EncSplit C := by
  have reversed : ComputableInPolyTime List.reverse C C := by fun_prop
  exact (reversed.comp splitFold_poly).of_enc_eq (fun p => by
    change C (split p.1 p.2) = C ((p.1.foldl splitStep [p.2]).reverse)
    rw [fold_split,List.reverse_nil,List.nil_append])

theorem output_poly :
    ComputableInPolyTime (fun x : Query => output x.1 x.2) Enc C := by
  let plan := snd C Q
  have row := RelayUnion.boundary_poly.comp plan
  have privateNames := RelayUnion.names_poly.comp plan
  have work := split_poly.comp (privateNames.prod row)
  exact (RelayUnion.taut_poly.comp row).ite RelayUnion.frame_poly (listAppend' work RelayUnion.frame_poly)

theorem isolated_poly :
    ComputableInPolyTime (fun x : Query => isolated x.1 x.2) Enc encBool := by
  let plan := snd C Q
  let original := fst C Q
  let ns := RelayUnion.names_poly.comp plan
  let row := RelayUnion.boundary_poly.comp plan
  have nonempty := bool_not.comp ((listIsEmpty' A).comp plan)
  let nameCount := length_list encNat
  have distinct := beq (nameCount.comp ((AutarkyProfile.dedup_poly encNat).comp ns)) (nameCount.comp ns)
  have separated := bool_not.comp (SharedRelay.touches_poly.comp (ns.prod row))
  let originalAt := (fst Enc R).fst'
  let planAt := (fst Enc R).snd'
  let entry := snd Enc R
  have listed := allWithInput (test := fun (x : Query) r => x.1.contains r)
    (RelayUnion.block_poly.comp plan) (contains originalAt entry)
  have covered := allWithInput (test := fun (x : Query) r => !touches (names x.2) r || (RelayUnion.block x.2).contains r)
    original (bool_or' (bool_not.comp RelayUnion.queryTouches_poly) (contains (RelayUnion.block_poly.comp planAt) entry))
  exact bool_and' (bool_and' (bool_and' (bool_and' nonempty distinct) separated) listed) covered

theorem admissible_poly :
    ComputableInPolyTime (fun x : Query => admissible x.1 x.2) Enc encBool := by
  let plan := snd C Q
  have row := RelayUnion.boundary_poly.comp plan
  have count := (length_list encNat).comp (RelayUnion.names_poly.comp plan)
  have enough := unary_le' ((length_list L).comp row) (unary_add' count (const 3))
  have skip := RelayUnion.taut_poly.comp row
  let size := length_list R
  have smaller := unary_lt' (size.comp output_poly) (size.comp (fst C Q))
  exact bool_and' (bool_and' isolated_poly (bool_or' skip enough)) smaller

theorem pick_poly : ComputableInPolyTime pick C (encOption R) :=
  findWithInput id' (admissible_poly.comp ((fst C R).prod RelayUnion.candidate_poly))

theorem advance_poly : ComputableInPolyTime advance C C :=
  (optionElimWithInput (body := fun f r => output f (RelayUnion.candidate f r)) pick_poly id'
    (output_poly.comp ((fst C R).prod RelayUnion.candidate_poly))).of_enc_eq (fun f => by
      cases h : pick f <;> simp [advance,h])

private theorem append_bits (f g : CNF Nat) : (C (f ++ g)).length = (C f).length + (C g).length := by
  change (encList R (f ++ g)).length = _
  rw [encList_append,List.length_append]

theorem output_bits {f : CNF Nat} {p : Plan} (pass : admissible f p = true) :
    (C (output f p)).length ≤ (C f).length := by
  by_cases hit : taut (boundary p) = true
  · rw [output,ite_eq_left hit]
    exact length_encList_sublist R List.filter_sublist
  let generated := split (names p) (boundary p)
  let old := removed f p
  have parts : (C f).length = (C old).length + (C (frame f p)).length := by
    rw [← append_bits]
    exact (RelayUnion.perm_bits R (List.filter_append_perm (touches (names p)) f)).symm
  have subperm := split_paid_literals (admissible_spec pass).1
  obtain ⟨ordered,perm,sub⟩ := List.subperm_iff.mp subperm
  have literalSize : (R generated.flatten).length ≤ (R old.flatten).length :=
    (length_encList_sublist L sub).trans_eq (RelayUnion.perm_bits L perm)
  have clauseCount : generated.length < old.length := by
    have shorter := (admissible_spec pass).2.2
    rw [output,ite_eq_right hit,List.length_append] at shorter
    have total : old.length + (frame f p).length = f.length := by
      change (f.filter (touches (names p))).length +
        (f.filter (fun r => !touches (names p) r)).length = f.length
      simpa only [List.length_append] using (List.filter_append_perm (touches (names p)) f).length_eq
    change generated.length + (frame f p).length < f.length at shorter
    omega
  have folded : (C generated).length ≤ (C old).length := by
    rw [RelayUnion.flatten_budget,RelayUnion.flatten_budget]
    change 2*(R generated.flatten).length+generated.length ≤ 2*(R old.flatten).length+old.length
    omega
  rw [output,ite_eq_right hit,append_bits,parts]
  exact Nat.add_le_add_right folded _

theorem advance_bits (f : CNF Nat) : (C (advance f)).length ≤ (C f).length := by
  cases hit : pick f with
  | none => simp [advance,hit]
  | some r => simpa only [advance,hit,Option.elim_some] using output_bits (picked_admissible hit)

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  (iterate_spec (length_list R) id' advance_poly (fun f _ g => (C g).length ≤ (C f).length)
    (fun _ => le_rfl) (fun _ _ g _ bound => (advance_bits g).trans bound)
    PolyBounded.self (fun _ _ _ _ h => h)).1

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) :=
  RelayUnion.refute_poly.comp sweep_poly

end CanonicalResidual.ProjectionWidth.RelayChain

#print axioms CanonicalResidual.ProjectionWidth.RelayChain.split_poly
#print axioms CanonicalResidual.ProjectionWidth.RelayChain.output_bits
#print axioms CanonicalResidual.ProjectionWidth.RelayChain.refute_poly
