import ResidualColourPaletteBoundarySharedHead

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.SharedHead

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open Native (State encState source left right carry)

set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

private abbrev L := encPair encNat encBool
private abbrev R := encList L
private abbrev K := encPair L L
private abbrev V := encPair K L
private abbrev Q := encPair encCNF K
private abbrev Z := XORSAT.encoding

private theorem length_is_three : ComputableInPolyTime (fun c : Clause Nat => c.length == 3) R encBool :=
  beq (length_list L) (const (encOut := encUnary) 3)

@[fun_prop] private theorem slot_poly (n : Nat) :
    ComputableInPolyTime (fun c => CrossingCore.slot c n) R L := by
  unfold CrossingCore.slot
  rw [show (fun c : Clause Nat => List.getD c n (0,true)) =
      (fun c => (c[n]?).getD (0,true)) by funext c; rw [List.getD_eq_getElem?_getD]]
  exact listGetDWithInput id' (const n) (0,true)

private theorem views_poly : ComputableInPolyTime views R (encList V) := by
  let p := slot_poly 0
  let q := slot_poly 1
  let r := slot_poly 2
  let all := cons' ((p.prod q).prod r) (cons' ((p.prod r).prod q) (cons' ((q.prod r).prod p) (const [])))
  apply (length_is_three.ite all (const [])).of_enc_eq
  intro c
  rcases c with _ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,cs⟩⟩⟩⟩ <;> rfl

private theorem fits_head_poly :
    ComputableInPolyTime (fun q : Head × View => fitsHead q.1 q.2) (encPair K V) encBool := by
  let head := fst K V
  let key := (fst K L).comp (snd K V)
  let first := (fst L L).comp key
  let second := (snd L L).comp key
  exact bool_or' (beq key head) (beq (second.prod first) head)

private theorem tail_at_poly :
    ComputableInPolyTime (fun q : Head × Clause Nat => tailAt q.1 q.2) (encPair K R) (encOption L) := by
  let input := encPair K R
  have check : ComputableInPolyTime (fun q : (Head × Clause Nat) × View => fitsHead q.1.1 q.2)
      (encPair input V) encBool :=
    fits_head_poly.comp (((fst K R).comp (fst input V)).prod (snd input V))
  have find : ComputableInPolyTime (fun q : Head × Clause Nat => (views q.2).find? (fitsHead q.1))
      input (encOption V) := findWithInput (views_poly.comp (snd K R)) check
  exact optionMapWithInput (f := fun (_ : Head × Clause Nat) (v : View) => v.2) find
    ((snd K L).comp (snd input V))

private theorem tail_scan_poly :
    ComputableInPolyTime (fun x : (CNF Nat × Head) × Clause Nat => tailAt x.1.2 x.2)
      (encPair Q R) (encOption L) :=
  tail_at_poly.comp (((snd encCNF K).comp (fst Q R)).prod (snd Q R))

private theorem tail_rows_poly :
    ComputableInPolyTime (fun q : CNF Nat × Head => tailRows q.1 q.2) Q (encList L) := by
  let In := encPair Q R
  have item := optionElimWithInput (body := fun (_ : (CNF Nat × Head) × Clause Nat) t => [t])
    tail_scan_poly (const (encOut := encList L) []) (cons' (snd In L) (const []))
  have itemList : ComputableInPolyTime (fun q : (CNF Nat × Head) × Clause Nat =>
      (tailAt q.1.2 q.2).toList) In (encList L) :=
    item.of_enc_eq (fun q => by cases tailAt q.1.2 q.2 <;> rfl)
  have run := flatMapWithInput (f := fun (q : CNF Nat × Head) c => (tailAt q.2 c).toList) (fst encCNF K)
    itemList
  refine run.of_enc_eq (fun q => congrArg (encList L) ?_)
  change q.1.filterMap (tailAt q.2) = (q.1.flatMap fun c => (tailAt q.2 c).toList)
  induction q.1 with
  | nil => rfl
  | cons a l ih => cases h : tailAt q.2 a <;> simp [h,ih]

private theorem remaining_poly :
    ComputableInPolyTime (fun q : CNF Nat × Head => remaining q.1 q.2) Q encCNF := by
  exact filterWithInput (test := fun (q : CNF Nat × Head) c => !(tailAt q.2 c).isSome)
    (fst encCNF K) (bool_not.comp (optionIsSome tail_scan_poly))

private theorem candidates_poly : ComputableInPolyTime candidates encCNF (encList K) := by
  let names := (ComputableInPolyTime.map (fst K L)).comp views_poly
  have emit := (flatten K).comp (ComputableInPolyTime.map names)
  change ComputableInPolyTime (fun f : List (Clause Nat) => f.flatMap fun c => (views c).map Prod.fst)
    (encList R) (encList K)
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using emit

private theorem profitable_poly : ComputableInPolyTime profitable Q encBool :=
  unary_le' (const 2) ((length_list L).comp tail_rows_poly)

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption K) :=
  findWithInput candidates_poly profitable_poly

@[fun_prop] private theorem source_poly : ComputableInPolyTime source encNat encNat := by unfold source; fun_prop

@[fun_prop] private theorem left_poly : ComputableInPolyTime left encUnary encNat := by
  have binary : ComputableInPolyTime left encNat encNat := by unfold left; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem right_poly : ComputableInPolyTime right encUnary encNat := by
  have binary : ComputableInPolyTime right encNat encNat := by unfold right; fun_prop
  exact binary.comp unary_to_binary

@[fun_prop] private theorem carry_poly : ComputableInPolyTime carry L L := by unfold carry; fun_prop

private theorem gate_rows_poly :
    ComputableInPolyTime (fun q : Nat × Head => gateRows q.1 q.2) (encPair encUnary K) encCNF := by
  unfold gateRows
  fun_prop

private theorem gate_equation_poly :
    ComputableInPolyTime (fun q : Nat × Head => gateEquation q.1 q.2)
      (encPair encUnary K) (encAffineEquation encNat) := by
  unfold gateEquation
  fun_prop

private theorem fans_poly :
    ComputableInPolyTime (fun q : Nat × List (Literal Nat) => fans q.1 q.2) (encPair encUnary (encList L)) encCNF := by
  let F := encPair encUnary (encList L)
  let n := (fst encUnary (encList L)).comp (fst F L)
  let t := snd F L
  have row : ComputableInPolyTime (fun q : (Nat × List (Literal Nat)) × Literal Nat =>
      [(left q.1.1,true),carry q.2]) (encPair F L) R :=
    cons' ((left_poly.comp n).prod (const true)) (cons' (carry_poly.comp t) (const []))
  exact mapWithInput (snd encUnary (encList L)) row

attribute [local irreducible] ComputableInPolyTime Native.compile gateRows gateEquation fans in
theorem factor_poly : ComputableInPolyTime (fun x : CNF Nat × Head => factor x.1 x.2) Q encState := by
  let head := snd encCNF K
  let n := (length_list R).comp (fst encCNF K)
  let part := Native.compile_poly.comp remaining_poly
  have gates := gate_rows_poly.comp (n.prod head)
  have tails := fans_poly.comp (n.prod tail_rows_poly)
  have eq := gate_equation_poly.comp (n.prod head)
  have affine : ComputableInPolyTime (fun q : CNF Nat × Head => (Native.compile (remaining q.1 q.2)).2 ++
      [gateEquation q.1.length q.2]) Q Z :=
    listAppend' ((snd encCNF Z).comp part) (cons' eq (const []))
  exact (listAppend' (listAppend' ((fst encCNF Z).comp part) gates) tails).prod affine

attribute [local irreducible] ComputableInPolyTime Native.compile factor in
theorem compress_poly : ComputableInPolyTime compress encCNF encState :=
  (optionElimWithInput (body := factor) pick_poly Native.compile_poly factor_poly).of_enc_eq
    (fun f => by cases h : pick f <;> simp [compress,h])

def exactlyThree (f : CNF Nat) : Bool := f.all fun c => c.length == 3

private theorem exactly_three_iff (f : CNF Nat) :
    exactlyThree f = true ↔ ∀ c ∈ f,c.length = 3 := by
  simp [exactlyThree,List.all_eq_true]

def encode (f : CNF Nat) : State := if exactlyThree f then compress f else Native.encode f

attribute [local irreducible] ComputableInPolyTime compress Native.encode in
theorem encode_poly : ComputableInPolyTime encode encCNF encState := by
  have gate : ComputableInPolyTime exactlyThree encCNF encBool := by
    change ComputableInPolyTime exactlyThree (encList R) encBool
    exact allWithInput (test := fun (_ : CNF Nat) c => c.length == 3) id'
      (length_is_three.comp (snd (encList R) R))
  exact gate.ite compress_poly Native.encode_poly

theorem encode_exact (f : CNF Nat) : Native.Feasible (encode f) ↔ f.Satisfiable := by
  unfold encode
  split
  · rename_i yes
    have width := (exactly_three_iff f).mp yes
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b ∘ source,(compress_project f width _).mpr ⟨b,hb,rfl⟩⟩
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb,_⟩ := (compress_project f width a).mp ha
      exact ⟨b,hb⟩
  · exact Native.encode_exact f

private def tautHead : Head := ((0,true),(0,false))

private def tautPrefix : CNF Nat :=
  [[tautHead.1,tautHead.2,(1,true)],[tautHead.1,tautHead.2,(2,true)]]

private def withProfitableGroup (f : CNF Nat) : CNF Nat :=
  tautPrefix ++ SupportBlindReduction.reduceThreeSAT (toThreeSAT f)

private theorem prefixed_pick (f : CNF Nat) : pick (withProfitableGroup f) = some tautHead := by
  have good : profitable (withProfitableGroup f,tautHead) = true := by
    apply decide_eq_true
    have prefixTails : tailRows tautPrefix tautHead = [(1,true),(2,true)] := by decide +kernel
    change 2 ≤ ((tautPrefix ++ SupportBlindReduction.reduceThreeSAT (toThreeSAT f)).filterMap _).length
    rw [List.filterMap_append]
    change 2 ≤ (tailRows tautPrefix tautHead ++ _).length
    simp [prefixTails]
  have first : candidates (withProfitableGroup f) =
      tautHead :: (((tautHead.1,(1,true)) : Head) :: ((tautHead.2,(1,true)) : Head) ::
        candidates ([tautHead.1,tautHead.2,(2,true)] :: SupportBlindReduction.reduceThreeSAT (toThreeSAT f))) := rfl
  simp only [pick,first,List.find?_cons,good]

private theorem prefixed_sat (f : CNF Nat) : (withProfitableGroup f).Satisfiable ↔ f.Satisfiable := by
  let g := SupportBlindReduction.reduceThreeSAT (toThreeSAT f)
  have taut (a : Nat → Bool) : tautPrefix.eval a = true := by
    cases h : a 0 <;> simp [tautPrefix,tautHead,CNF.eval_cons,Clause.eval_cons,Literal.eval,h]
  have prefixed : (withProfitableGroup f).Satisfiable ↔ g.Satisfiable := by
    unfold CNF.Satisfiable
    exact exists_congr (fun a => by simp [withProfitableGroup,g,CNF.eval_append,taut a])
  have same := SupportBlindReduction.reduceThreeSAT_correct (toThreeSAT f)
  have shape := SupportBlindReduction.reduceThreeSAT_shape (toThreeSAT f)
  change toThreeSAT f ∈ ThreeSAT ↔ DistinctSupports.DistinctThree g ∧ g.Satisfiable at same
  rw [and_iff_right shape] at same
  exact prefixed.trans (same.symm.trans ((mem_ThreeSAT_toThreeSAT_iff f).trans mem_SAT))

theorem profitable_range_np_hard :
    NPHard encState {q | (∃ f k,pick f = some k ∧ encode f = q) ∧ Native.Feasible q} := by
  have addGroup : ComputableInPolyTime withProfitableGroup encCNF encCNF :=
    listAppend' (const tautPrefix) (SupportBlindReduction.reduceThreeSAT_poly.comp computableInPolyTime_toThreeSAT)
  refine CookLevin.SAT_npComplete.2.trans ⟨encode ∘ withProfitableGroup,encode_poly.comp addGroup,?_⟩
  intro f
  have range : ∃ g k,pick g = some k ∧ encode g = encode (withProfitableGroup f) :=
    ⟨withProfitableGroup f,tautHead,prefixed_pick f,rfl⟩
  exact mem_SAT.trans ((and_iff_right range).trans ((encode_exact _).trans (prefixed_sat f))).symm

private def head : Head := ((0,true),(1,true))

private def repeated (ts : List (Literal Nat)) : CNF Nat := ts.map fun t => [head.1,head.2,t]

private theorem repeated_tails (ts : List (Literal Nat)) : tailRows (repeated ts) head = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have first : tailAt head [head.1,head.2,t] = some t := by
      simp [tailAt,views,fitsHead]
    rw [tailRows,repeated,List.map_cons,List.filterMap_cons,first]
    exact congrArg (List.cons t) ih

private theorem repeated_remaining (ts : List (Literal Nat)) : remaining (repeated ts) head = [] := by
  have eq := partition_length (repeated ts) head
  rw [repeated_tails] at eq
  have length : (repeated ts).length = ts.length := by simp [repeated]
  rw [length] at eq
  exact List.length_eq_zero_iff.mp (by omega)

theorem shared_family_counts (ts : List (Literal Nat)) (size : 2 ≤ ts.length) :
    pick (repeated ts) = some head ∧
      (encode (repeated ts)).1.length = ts.length + 2 ∧ (encode (repeated ts)).2.length = 1 ∧
      (remaining (repeated ts) head).length = 0 := by
  let f := repeated ts
  have good : profitable (f,head) = true := by
    change decide (2 ≤ (tailRows (repeated ts) head).length) = true
    rw [repeated_tails]
    exact decide_eq_true size
  have found : pick f = some head := by
    cases ts with
    | nil => simp at size
    | cons t rest =>
      have c : candidates f = head :: (((head.1,t) : Head) :: ((head.2,t) : Head) :: candidates (repeated rest)) := rfl
      rw [pick,c,List.find?_cons,good]
  have exactRows : exactlyThree f = true := (exactly_three_iff f).mpr (by
    intro c hc
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
    rfl)
  have sizes := factor_counts f head
  have old := Native.compile_counts f
  have input : f.length = ts.length := by simp [f,repeated]
  have tail := repeated_tails ts
  have rest := repeated_remaining ts
  change tailRows f head = ts at tail
  change remaining f head = [] at rest
  have compiled : encode f = factor f head := by simp [encode,exactRows,compress,found]
  rw [old.1,old.2,input,tail] at sizes
  change pick f = some head ∧ (encode f).1.length = ts.length + 2 ∧
    (encode f).2.length = 1 ∧ (remaining f head).length = 0
  rw [compiled]
  exact ⟨found,by omega,by omega,by simp [rest]⟩

private def swappedPair (sign : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(3,true),(1,true),(0,sign)]]

theorem one_sign_controls :
    pick (swappedPair true) = some ((0,true),(1,true)) ∧ pick (swappedPair false) = none ∧
      (encode (swappedPair true)).2.length = 1 ∧ (encode (swappedPair false)).2.length = 2 ∧
      (swappedPair true).eval (fun x => x == 0) = true ∧
      (swappedPair false).eval (fun x => x == 0) = false := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.SharedHead
