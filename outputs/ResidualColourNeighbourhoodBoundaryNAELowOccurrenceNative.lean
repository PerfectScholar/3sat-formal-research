import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceQueue
import ResidualColourNeighbourhoodBoundaryNAEPhaseGroupNative

namespace CanonicalResidual.NAE.LowOccurrence

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encList R
private abbrev V := encList N
private abbrev S := encPair C V

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem tautology_poly : ComputableInPolyTime tautology R B := by
  let frame := fst R L
  let l := snd R L
  exact anyWithInput (test := fun (r : Row) l => r.contains (opposite l))
    (id' (encIn := R)) (contains frame (opposite_poly.comp l))

theorem clean_poly : ComputableInPolyTime clean R C :=
  tautology_poly.ite (const []) (cons' (AutarkyProfile.dedup_poly L) (const []))

theorem normalize_poly : ComputableInPolyTime normalize C C :=
  (flatten R).comp (map clean_poly)

theorem vars_poly : ComputableInPolyTime (CNF.vars : Formula → List Nat) C V :=
  (map (fst N B)).comp (flatten L)

private theorem carries_poly : ComputableInPolyTime (fun p : Nat × Row => carries p.1 p.2)
    (encPair N R) B :=
  contains ((map (fst N B)).comp (snd N R)) (fst N R)

theorem hit_poly : ComputableInPolyTime (fun p : Formula × Nat => hitRows p.1 p.2)
    (encPair C N) C := by
  let frame := fst (encPair C N) R
  let r := snd (encPair C N) R
  exact filterWithInput (test := fun (p : Formula × Nat) r => carries p.2 r)
    (fst C N) (carries_poly.comp (frame.snd'.prod r))

theorem rest_poly : ComputableInPolyTime (fun p : Formula × Nat => restRows p.1 p.2)
    (encPair C N) C := by
  let frame := fst (encPair C N) R
  let r := snd (encPair C N) R
  exact filterWithInput (test := fun (p : Formula × Nat) r => !carries p.2 r)
    (fst C N) (bool_not.comp (carries_poly.comp (frame.snd'.prod r)))

private theorem tail_poly : ComputableInPolyTime (fun p : Nat × Row => tailAt p.1 p.2)
    (encPair N R) R := by
  let frame := fst (encPair N R) L
  let l := snd (encPair N R) L
  exact filterWithInput (test := fun (p : Nat × Row) l => l.1 != p.1)
    (snd N R) (bool_not.comp (beq l.fst' frame.fst'))

private theorem sign_poly : ComputableInPolyTime (fun p : Nat × Row => signAt p.1 p.2)
    (encPair N R) B :=
  contains (snd N R) ((fst N R).prod (const (encOut := B) true))

private abbrev PairAt := encPair N (encPair R R)

theorem fused_poly :
    ComputableInPolyTime (fun p : Nat × (Row × Row) => fused p.1 p.2.1 p.2.2) PairAt R := by
  let x := fst N (encPair R R)
  let rows := snd N (encPair R R)
  let first := x.prod rows.fst'
  let next := x.prod rows.snd'
  let firstTail := tail_poly.comp first
  let nextTail := tail_poly.comp next
  let same := beq (sign_poly.comp first) (sign_poly.comp next)
  exact listAppend' firstTail (same.ite ((map opposite_poly).comp nextTail) nextTail)

theorem row_at_poly (i : Nat) :
    ComputableInPolyTime (fun f : Formula => f.getD i []) C R :=
  listGetDWithInput (id' (encIn := C)) (const (encOut := U) i) []

theorem replacement_poly :
    ComputableInPolyTime (fun p : Formula × Nat => replacement p.1 p.2) (encPair C N) (encOption C) := by
  let f := fst C N
  let x := snd C N
  let size := (length_list_binary R).comp f
  let rows := ((row_at_poly 0).comp f).prod ((row_at_poly 1).comp f)
  let result := (optionSome C).comp (clean_poly.comp (fused_poly.comp (x.prod rows)))
  refine ((beq size (const 1)).ite (const (some [])) ((beq size (const 2)).ite result (const none))).of_enc_eq ?_
  rintro ⟨f,v⟩
  rcases f with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩ <;>
    simp [replacement,List.getD,Function.comp_def]

theorem count_poly : ComputableInPolyTime (fun p : Formula × Nat => p.1.vars.count p.2)
    (encPair C N) N := by
  let frame := fst (encPair C N) N
  let x := snd (encPair C N) N
  let selected := filterWithInput (test := fun (p : Formula × Nat) x => x == p.2)
    (vars_poly.comp (fst C N)) (beq x frame.snd')
  exact ((length_list_binary N).comp selected).of_enc_eq (fun p => by
    simp [List.count_eq_length_filter])

private theorem wake_poly :
    ComputableInPolyTime (fun p : Formula × Formula => wake p.1 p.2) (encPair C C) V := by
  let frame := fst (encPair C C) N
  let x := snd (encPair C C) N
  let old := count_poly.comp (frame.fst'.prod x)
  let new := count_poly.comp (frame.snd'.prod x)
  exact filterWithInput
    (test := fun (p : Formula × Formula) x => decide (p.2.vars.count x < p.1.vars.count x))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C C)) (binary_lt' new old)

theorem small_row_poly : ComputableInPolyTime smallRow C B :=
  anyWithInput (test := fun (_ : Formula) (r : Row) => decide (r.length < 2)) (id' (encIn := C))
    ((binary_lt' (length_list_binary L) (const 2)).comp (snd C R))

private abbrev Update := encPair C (encPair N V)
private abbrev Scan := encPair Update C

private theorem tick_poly : ComputableInPolyTime tick S S := by
  let formula := fst C V
  let queue := snd C V
  let first := listHeadDWithInput queue (const (encOut := N) 0)
  let remaining := (listTail N).comp queue
  let context := formula.prod (first.prod remaining)
  let incident := hit_poly.comp (formula.prod first)
  let request := context.prod incident
  let scan := fst Update C
  let identity := scan.fst'.prod scan.snd'.snd'
  let tryEdit := replacement_poly.comp ((snd Update C).prod scan.snd'.fst')
  let stepArg := fst Scan C
  let summary := snd Scan C
  let kept := rest_poly.comp (stepArg.fst'.fst'.prod stepArg.fst'.snd'.fst')
  let more := wake_poly.comp (stepArg.snd'.prod summary)
  let updated := (listAppend' summary kept).prod (listAppend' stepArg.fst'.snd'.snd' more)
  let step := optionElimWithInput
    (body := fun (p : (Formula × (Nat × List Nat)) × Formula) (g : Formula) =>
      (g ++ restRows p.1.1 p.1.2.1,p.1.2.2 ++ wake p.2 g))
    tryEdit identity updated
  let terminal := bool_or' (small_row_poly.comp formula) ((listIsEmpty' N).comp queue)
  refine (terminal.ite (id' (encIn := S)) (step.comp request)).of_enc_eq ?_
  rintro ⟨f,queue⟩
  cases queue with
  | nil => by_cases small : smallRow f = true <;> simp [tick,small]
  | cons x xs =>
    by_cases small : smallRow f = true
    · simp [tick,small]
    · cases edit : replacement (hitRows f x) x <;> simp [tick,small,edit]

private theorem enc_subperm {α : Type} (e : α ↪ List Bool) {xs ys : List α} (sub : xs.Subperm ys) :
    (encList e xs).length ≤ (encList e ys).length := by
  obtain ⟨zs,order,smaller⟩ := List.subperm_iff.mp sub
  have same : (encList e zs).length = (encList e ys).length := by
    rw [length_encList,length_encList]
    exact (order.map _).sum_eq
  exact (length_encList_sublist e smaller).trans_eq same

private theorem flipped_size (r : Row) : (R (r.map opposite)).length ≤ (R r).length := by
  apply length_encList_map_le L L
  intro l _
  simp [opposite,encBool_apply]

private theorem fused_size (v : Nat) (r s : Row) :
    (R (fused v r s)).length ≤ (R r).length + (R s).length := by
  have first : (R (tailAt v r)).length ≤ (R r).length := length_encList_sublist L List.filter_sublist
  have next : (R (tailAt v s)).length ≤ (R s).length := length_encList_sublist L List.filter_sublist
  have both : (R ((tailAt v s).map opposite)).length ≤ (R s).length :=
    (flipped_size (tailAt v s)).trans next
  unfold fused
  change (encList L (_ ++ _)).length ≤ _
  rw [encList_append,List.length_append]
  change (R (tailAt v r)).length + (R (if _ then _ else _)).length ≤ _
  split <;> omega

private theorem cnf_size_append (f g : Formula) :
    (C (f ++ g)).length = (C f).length + (C g).length := by
  change (encList R (f ++ g)).length = _
  rw [encList_append,List.length_append]

private theorem clean_size (r : Row) : (C (clean r)).length ≤ 2 * (R r).length + 2 := by
  have dedup : (R r.dedup).length ≤ (R r).length := length_encList_sublist L (List.dedup_sublist r)
  unfold clean
  split
  · change 0 ≤ _
    omega
  · change (encList R [r.dedup]).length ≤ _
    simp only [encList_cons,encList_nil,List.length_append,List.length_nil,length_frame]
    omega

private theorem replacement_size {incident summary : Formula} {v : Nat}
    (found : replacement incident v = some summary) : (C summary).length ≤ (C incident).length := by
  rcases incident with _ | ⟨r,_ | ⟨s,_ | ⟨t,ts⟩⟩⟩
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    exact length_encList_sublist R (List.nil_sublist _)
  · obtain rfl := (Option.some.inj found).symm
    have fusedBound := fused_size v r s
    have cleanBound := clean_size (fused v r s)
    change _ ≤ (encList R [r,s]).length
    simp only [encList_cons,encList_nil,List.length_append,List.length_nil,length_frame]
    omega
  · contradiction

private theorem tick_size (s : State) : (C (tick s).1).length ≤ (C s.1).length := by
  rcases s with ⟨f,queue⟩
  by_cases small : smallRow f = true
  · simp [tick,small]
  cases queue with
  | nil => simp [tick,small]
  | cons x xs =>
    cases edit : replacement (hitRows f x) x with
    | none => simp [tick,small,edit]
    | some summary =>
      have bound := replacement_size edit
      have old : (C (hitRows f x ++ restRows f x)).length ≤ (C f).length :=
        enc_subperm R (hit_rest_perm f x).subperm
      rw [cnf_size_append] at old
      have next : tick (f,x::xs) = (summary ++ restRows f x,xs ++ wake (hitRows f x) summary) := by
        simp [tick,small,edit]
      rw [next]
      change (C (summary ++ restRows f x)).length ≤ (C f).length
      rw [cnf_size_append]
      omega

private theorem rounds_size (f : Formula) (i : Nat) : (C (rounds f i).1).length ≤ (C f).length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact (tick_size (rounds f i)).trans ih

theorem core_poly : ComputableInPolyTime core C C := by
  let f := normalize_poly
  let vars := vars_poly.comp f
  let names := (CNF.computableInPolyTime_distinctVars N).comp f
  let begin := f.prod names
  let bound := f.prod (listAppend' names vars)
  let counter : ComputableInPolyTime (fun f => fuel (normalize f)) C U :=
    unary_add' ((length_list N).comp names) ((length_list N).comp vars)
  let update := tick_poly.comp (snd C S)
  have size (f : Formula) (i : Nat) :
      (S (rounds (normalize f) i)).length ≤ (S (normalize f,(normalize f).distinctVars ++ (normalize f).vars)).length := by
    have rows := rounds_size (normalize f) i
    have props := rounds_valid (normalize f) (normalize_distinct f) i
    have queueSub :
        List.Sublist (rounds (normalize f) i).2 ((rounds (normalize f) i).2 ++ (rounds (normalize f) i).1.vars) :=
      (List.prefix_append _ _).sublist
    have names := enc_subperm N (queueSub.subperm.trans props.work)
    change (V (rounds (normalize f) i).2).length ≤
      (V ((normalize f).distinctVars ++ (normalize f).vars)).length at names
    simp only [length_encPair]
    omega
  have replay := iterateWith (step := fun (_ : Formula) s => tick s) (id' (encIn := C))
    counter begin update bound.polyBounded_length (fun f i _ => size f i)
  exact (fst C V).comp replay

#print axioms core_poly

end CanonicalResidual.NAE.LowOccurrence

