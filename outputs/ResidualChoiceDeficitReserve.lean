import ResidualChoiceDeficit

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit

open ConflictTransversal ConflictTransversal.ClassRelaxation
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)

abbrev Mark := Nat × OptionLabel
abbrev Pair := Mark × Mark
abbrev Plan := List Pair

def marked (q : Input) : List Mark := q.1.1.zipIdx.flatMap (fun r => (menu q r.1).map (r.2,·))

theorem marked_exact {q : Input} (shape : Shape q) (x : Mark) : x ∈ marked q ↔
    ∃ h : x.1 < q.1.1.length, (system q shape).offers ⟨x.1,h⟩ x.2 := by
  rcases x with ⟨i,x⟩
  constructor
  · intro used
    obtain ⟨⟨row,j⟩,seen,hit⟩ := List.mem_flatMap.mp used
    obtain ⟨item,itemHere,equal⟩ := List.mem_map.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    obtain ⟨inside,atRow⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp seen)
    exact ⟨inside,(menu_exact shape ⟨j,inside⟩ item).mp (atRow.symm ▸ itemHere)⟩
  · rintro ⟨inside,used⟩
    exact List.mem_flatMap.mpr ⟨(q.1.1[i],i),List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem inside),List.mem_map_of_mem ((menu_exact shape ⟨i,inside⟩ x).mpr used)⟩

def key (e : Pair) : Color := e.1.2.2

def candidate (q : Input) (x y : Mark) : Bool :=
  decide (x.1 < y.1) && (x.2.2 == y.2.2) && !blocked q x.2.1 y.2.1

def pool (q : Input) : List Pair :=
  let ms := marked q
  (ms.flatMap (fun x => (ms.filter (candidate q x)).map (x,·))).dedup

theorem pool_exact {q : Input} {x y : Mark} : (x,y) ∈ pool q ↔
    x ∈ marked q ∧ y ∈ marked q ∧ x.1 < y.1 ∧ x.2.2 = y.2.2 ∧ ¬ Adjacent q.1.2 x.2.1 y.2.1 := by
  have noEdge := not_congr (blocked_exact (q := q) (u := x.2.1) (v := y.2.1))
  have test : candidate q x y = true ↔ x.1 < y.1 ∧ x.2.2 = y.2.2 ∧ ¬ Adjacent q.1.2 x.2.1 y.2.1 := by
    simp only [candidate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,noEdge,and_assoc]
  constructor
  · intro used
    obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨seen,allowed⟩ := List.mem_filter.mp hb
    exact ⟨ha,seen,test.mp allowed⟩
  · rintro ⟨hx,hy,ok⟩
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨x,hx,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,test.mpr ok⟩)⟩)

def pins (es : Plan) : List Mark := es.flatMap (fun e => [e.1,e.2])
def occupied (es : Plan) : List Nat := (pins es).map Prod.fst
def consumed (es : Plan) : List Color := es.map key

def Clean (es : Plan) : Prop := (occupied es).Nodup ∧ (consumed es).Nodup

def distinctList {A : Type} [DecidableEq A] (xs : List A) : Bool := xs.dedup.length == xs.length

def clean (es : Plan) : Bool := distinctList (occupied es) && distinctList (consumed es)

theorem clean_exact (es : Plan) : clean es = true ↔ Clean es := by
  simp only [clean,Clean,distinctList,Bool.and_eq_true,beq_iff_eq,List.nodup_iff_length_dedup_eq]

private theorem pin_exact {es : Plan} {x : Mark} : x ∈ pins es ↔ ∃ e ∈ es, x = e.1 ∨ x = e.2 := by
  simp [pins]

private theorem row_pin {es : Plan} {i : Nat} : i ∈ occupied es ↔ ∃ x : OptionLabel, (i,x) ∈ pins es := by
  constructor
  · intro h
    obtain ⟨⟨j,x⟩,used,rfl⟩ := List.mem_map.mp h
    exact ⟨x,used⟩
  · rintro ⟨x,used⟩
    exact List.mem_map_of_mem used

private theorem pin_offered {q : Input} (shape : Shape q) {es : Plan} (valid : es ⊆ pool q)
    {i : At q} {x : OptionLabel} (pin : (i.val,x) ∈ pins es) : (system q shape).offers i x := by
  obtain ⟨e,seen,left | right⟩ := pin_exact.mp pin
  · exact ((marked_exact shape _).mp (left.symm ▸ (pool_exact.mp (valid seen)).1)).choose_spec
  · exact ((marked_exact shape _).mp (right.symm ▸ (pool_exact.mp (valid seen)).2.1)).choose_spec

def reserveRow (q : Input) (es : Plan) (r : List Vertex × Nat) : List Choice :=
  if (occupied es).contains r.2 then [ticket r.2]
  else ((menu q r.1).filter (fun x => !(consumed es).contains x.2)).map (code ∘ Prod.snd)

def reserved (q : Input) (es : Plan) : Lists := q.1.1.zipIdx.map (reserveRow q es)

private def permitted (es : Plan) (i : Nat) (x : OptionLabel) : Prop :=
  if i ∈ occupied es then (i,x) ∈ pins es else x.2 ∉ consumed es

private def emit (es : Plan) (i : Nat) (x : OptionLabel) : Choice :=
  if i ∈ occupied es then ticket i else code x.2

private theorem reserve_lengths (q : Input) (es : Plan) : (reserved q es).length = q.1.1.length := by
  simp [reserved]

private theorem reserved_at {q : Input} (shape : Shape q) {es : Plan} (valid : es ⊆ pool q)
    (i : At q) (c : Choice) : c ∈ (reserved q es)[i.val]'(by rw [reserve_lengths]; exact i.isLt) ↔
      ∃ x : OptionLabel, (system q shape).offers i x ∧ permitted es i.val x ∧ emit es i.val x = c := by
  have look : (reserved q es)[i.val]'(by rw [reserve_lengths]; exact i.isLt) =
      reserveRow q es (q.1.1[i.val],i.val) := by simp [reserved]
  rw [look]
  by_cases present : i.val ∈ occupied es
  · simp only [reserveRow,List.contains_iff_mem,present,ite_true,List.mem_singleton,permitted,emit]
    constructor
    · intro eq
      obtain ⟨x,pin⟩ := row_pin.mp present
      exact ⟨x,pin_offered shape valid pin,pin,eq.symm⟩
    · rintro ⟨_,_,_,eq⟩; exact eq.symm
  · simp only [reserveRow,List.contains_iff_mem,present,ite_false,List.mem_map,List.mem_filter,permitted,emit,Function.comp_apply,
      menu_exact shape,Bool.not_eq_true',Bool.eq_false_iff,and_assoc]
    exact exists_congr fun x => by
      have h : (consumed es).contains x.2 = true ↔ x.2 ∈ consumed es := List.contains_iff_mem
      exact and_congr_right (fun _ => and_congr_left (fun _ => not_congr h))

private theorem reserved_model {q : Input} (shape : Shape q) {es : Plan} (valid : es ⊆ pool q) :
    Matchable (reserved q es) ↔ ∃ pick : At q → OptionLabel,
      (∀ i, (system q shape).offers i (pick i)) ∧ (∀ i, permitted es i.val (pick i)) ∧
      Function.Injective (fun i => emit es i.val (pick i)) := by
  classical
  let eq := reserve_lengths q es
  constructor
  · rintro ⟨select,inj,mem⟩
    have options (i : At q) := (reserved_at shape valid i _).mp (mem (Fin.cast eq.symm i))
    let pick (i : At q) := Classical.choose (options i)
    have spec (i : At q) := Classical.choose_spec (options i)
    exact ⟨pick,fun i => (spec i).1,fun i => (spec i).2.1,fun i j same => Fin.ext
      (congrArg (fun a : Fin (reserved q es).length => a.val)
        (inj ((spec i).2.2.symm.trans (same.trans (spec j).2.2))))⟩
  · rintro ⟨pick,available,allow,distinct⟩
    let index (i : Fin (reserved q es).length) := Fin.cast eq i
    exact ⟨fun i => emit es (index i).val (pick (index i)),
      fun _ _ h => Fin.ext (congrArg (fun i : At q => i.val) (distinct h)),fun i =>
      (reserved_at shape valid (index i) _).mpr ⟨pick (index i),available _,allow _,rfl⟩⟩

theorem reserve_sound {q : Input} (shape : Shape q) {es : Plan} (valid : es ⊆ pool q)
    (cleanPlan : Clean es) (success : Matchable (reserved q es)) : HasTransversal q.1 := by
  obtain ⟨pick,haveOption,allowed,distinct⟩ := (reserved_model shape valid).mp success
  apply (valid_iff_transversal shape).mp
  refine ⟨pick,haveOption,fun i j off conflict => ?_⟩
  have eq : (pick i).2 = (pick j).2 := (system q shape).withinColor conflict
  have notBoth (same : emit es i.val (pick i) = emit es j.val (pick j)) : False := off (distinct same)
  have owner {x : Mark} (hit : x ∈ pins es) : ∃ e ∈ es, (x = e.1 ∨ x = e.2) ∧ x.2.2 = key e := by
    obtain ⟨e,used,h⟩ := pin_exact.mp hit
    refine ⟨e,used,h,?_⟩
    rcases h with rfl | rfl
    · rfl
    · exact (pool_exact.mp (valid used)).2.2.2.1.symm
  by_cases left : i.val ∈ occupied es <;> by_cases right : j.val ∈ occupied es
  · have hi : (i.val,pick i) ∈ pins es := by simpa [permitted,left] using allowed i
    have hj : (j.val,pick j) ∈ pins es := by simpa [permitted,right] using allowed j
    obtain ⟨e,he,ia,ie⟩ := owner hi
    obtain ⟨f,hf,ja,jf⟩ := owner hj
    have same : e = f := List.inj_on_of_nodup_map cleanPlan.2 he hf (ie.symm.trans (eq.trans jf))
    subst f
    have hand := (pool_exact.mp (valid he)).2.2.2.2
    have ij : i.val ≠ j.val := fun h => off (Fin.ext h)
    rcases ia with ia | ia <;> rcases ja with ja | ja
    · exact ij (congrArg Prod.fst (ia.trans ja.symm))
    · exact hand (by rw [← ia,← ja]; exact conflict.2.2)
    · exact hand (by rw [← ja,← ia]; exact conflict.2.2.symm)
    · exact ij (congrArg Prod.fst (ia.trans ja.symm))
  · have hi : (i.val,pick i) ∈ pins es := by simpa [permitted,left] using allowed i
    obtain ⟨e,he,_,tag⟩ := owner hi
    have outside : (pick j).2 ∉ consumed es := by simpa [permitted,right] using allowed j
    exact outside (List.mem_map.mpr ⟨e,he,tag.symm.trans eq⟩)
  · have hj : (j.val,pick j) ∈ pins es := by simpa [permitted,right] using allowed j
    obtain ⟨e,he,_,tag⟩ := owner hj
    have outside : (pick i).2 ∉ consumed es := by simpa [permitted,left] using allowed i
    exact outside (List.mem_map.mpr ⟨e,he,tag.symm.trans eq.symm⟩)
  · exact notBoth (by simp [emit,left,right,eq])

private def Describes {q : Input} (pick : At q → OptionLabel) (c : Color) (e : Pair) : Prop :=
  e ∈ pool q ∧ key e = c ∧
    (∀ i : At q, (pick i).2 = c ↔ i.val = e.1.1 ∨ i.val = e.2.1) ∧
    (∀ i : At q, i.val = e.1.1 → pick i = e.1.2) ∧
    (∀ i : At q, i.val = e.2.1 → pick i = e.2.2)

private theorem matching_pair {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) {c : Color}
    (usedTwice : c ∈ doubled (system q shape) pick) : ∃ e, Describes pick c e := by
  let p := system q shape
  have two : (fiber p pick c).card = 2 := (Finset.mem_filter.mp usedTwice).2
  obtain ⟨a,b,ne,classified⟩ := Finset.card_eq_two.mp two
  have atFiber (i : At q) : (pick i).2 = c ↔ i = a ∨ i = b := by
    change (p.color (pick i) = c) ↔ _
    rw [← show i ∈ fiber p pick c ↔ p.color (pick i) = c by simp [fiber],classified]
    simp
  have build {i j : At q} (lt : i.val < j.val) (lab : ∀ z : At q, (pick z).2 = c ↔ z = i ∨ z = j) :
      Describes pick c ((i.val,pick i),(j.val,pick j)) := by
    have first : (pick i).2 = c := (lab i).mpr (Or.inl rfl)
    have second : (pick j).2 = c := (lab j).mpr (Or.inr rfl)
    have notEdge : ¬ Adjacent q.1.2 (pick i).1 (pick j).1 := fun h =>
      valid.2 i j (fun eq => Nat.ne_of_lt lt (congrArg Fin.val eq)) ⟨(valid.1 i).2.1,(valid.1 j).2.1,h⟩
    refine ⟨pool_exact.mpr ⟨(marked_exact shape _).mpr ⟨i.isLt,valid.1 i⟩,
      (marked_exact shape _).mpr ⟨j.isLt,valid.1 j⟩,lt,first.trans second.symm,notEdge⟩,first,?_,?_,?_⟩
    · intro k
      exact (lab k).trans (or_congr ⟨congrArg Fin.val,Fin.ext⟩ ⟨congrArg Fin.val,Fin.ext⟩)
    · exact fun _ h => congrArg pick (Fin.ext h)
    · exact fun _ h => congrArg pick (Fin.ext h)
  rcases lt_or_gt_of_ne (fun eq => ne (Fin.ext eq)) with lt | gt
  · exact ⟨_,build lt atFiber⟩
  · exact ⟨_,build gt (fun i => (atFiber i).trans or_comm)⟩

def Realized {q : Input} (pick : At q → OptionLabel) (e : Pair) : Prop :=
  ∃ i j : At q, i.val = e.1.1 ∧ j.val = e.2.1 ∧ pick i = e.1.2 ∧ pick j = e.2.2

theorem extract_plan_realized {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) :
    ∃ es : Plan, es.length = (doubled (system q shape) pick).card ∧ es ⊆ pool q ∧ Clean es ∧
      Matchable (reserved q es) ∧ ∀ e ∈ es, Realized pick e := by
  classical
  let p := system q shape
  let ds := doubled p pick
  let names := ds.toList.attach
  have has (c : {c // c ∈ ds.toList}) : ∃ e, Describes pick c.val e :=
    matching_pair shape valid (Finset.mem_toList.mp c.property)
  let make (c : {c // c ∈ ds.toList}) := Classical.choose (has c)
  have spec (c : {c // c ∈ ds.toList}) := Classical.choose_spec (has c)
  let es := names.map make
  have describes {e : Pair} (seen : e ∈ es) : Describes pick (key e) e := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp seen
    rw [(spec c).2.1]
    exact spec c
  have full : es ⊆ pool q := fun _ h => (describes h).1
  have keyND : (consumed es).Nodup := by
    change ((names.map make).map key).Nodup
    rw [List.map_map]
    apply (Finset.nodup_toList ds).attach.map
    intro a b eq
    exact Subtype.ext ((spec a).2.1.symm.trans (eq.trans (spec b).2.1))
  have rows (e : Pair) (h : e ∈ es) : ∀ v ∈ [e.1.1,e.2.1], v < q.1.1.length := by
    obtain ⟨one,two,_,_,_⟩ := pool_exact.mp (full h)
    intro v hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact ((marked_exact shape _).mp one).choose
    · exact ((marked_exact shape _).mp two).choose
  have rowND : (occupied es).Nodup := by
    change (List.map Prod.fst (es.flatMap (fun e => [e.1,e.2]))).Nodup
    rw [List.map_flatMap]
    apply List.nodup_flatMap.mpr
    constructor
    · intro e found
      have ne : e.1.1 ≠ e.2.1 := Nat.ne_of_lt (pool_exact.mp (full found)).2.2.1
      simp [ne]
    · apply (List.pairwise_map.mp keyND).imp_of_mem
      intro e f he hf different
      change List.Disjoint [e.1.1,e.2.1] [f.1.1,f.2.1]
      rw [List.disjoint_left]
      intro v ve vf
      let i : At q := ⟨v,rows e he v ve⟩
      have left := (describes he).2.2.1 i |>.mpr (by simpa [i] using ve)
      have right := (describes hf).2.2.1 i |>.mpr (by simpa [i] using vf)
      exact different (left.symm.trans right)
  have hasRow {e : Pair} (he : e ∈ es) (i : At q) (claim : i.val = e.1.1 ∨ i.val = e.2.1) : i.val ∈ occupied es := by
    apply row_pin.mpr
    rcases claim with eq | eq
    · exact ⟨e.1.2,pin_exact.mpr ⟨e,he,Or.inl (Prod.ext eq rfl)⟩⟩
    · exact ⟨e.2.2,pin_exact.mpr ⟨e,he,Or.inr (Prod.ext eq rfl)⟩⟩
  have allows (i : At q) : permitted es i.val (pick i) := by
    by_cases hits : i.val ∈ occupied es
    · simp only [permitted,hits,ite_true]
      obtain ⟨other,seen⟩ := row_pin.mp hits
      obtain ⟨e,used,h⟩ := pin_exact.mp seen
      have tags := describes used
      apply pin_exact.mpr
      refine ⟨e,used,?_⟩
      rcases h with left | right
      · have eq := congrArg Prod.fst left
        exact Or.inl (Prod.ext eq (tags.2.2.2.1 i eq))
      · have eq := congrArg Prod.fst right
        exact Or.inr (Prod.ext eq (tags.2.2.2.2 i eq))
    · simp only [permitted,hits,ite_false]
      intro used
      obtain ⟨e,seen,eq⟩ := List.mem_map.mp used
      exact hits (hasRow seen i ((describes seen).2.2.1 i |>.mp eq.symm))
  have contains {c : Color} (seen : c ∈ ds) : c ∈ consumed es := by
    let item : {c // c ∈ ds.toList} := ⟨c,Finset.mem_toList.mpr seen⟩
    have inList : make item ∈ es := List.mem_map_of_mem (List.mem_attach _ item)
    exact List.mem_map.mpr ⟨_,inList,(spec item).2.1⟩
  have inject : Function.Injective (fun i => emit es i.val (pick i)) := by
    intro i j eq
    by_cases hi : i.val ∈ occupied es <;> by_cases hj : j.val ∈ occupied es
    · exact Fin.ext (ticket_injective (by simpa [emit,hi,hj] using eq))
    · simp [emit,hi,hj] at eq
    · simp [emit,hi,hj] at eq
    · have same := code_injective (by simpa only [emit,hi,hj,ite_false] using eq)
      by_contra distinct
      let c := (pick i).2
      have iIn : i ∈ fiber p pick c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      have jIn : j ∈ fiber p pick c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm⟩
      have two : 1 < (fiber p pick c).card := Finset.one_lt_card_iff.mpr ⟨i,j,iIn,jIn,distinct⟩
      have cap : (fiber p pick c).card ≤ 2 := at_most_two_per_class shape valid c
      have twice : c ∈ ds := Finset.mem_filter.mpr ⟨(mem_used p).mpr ⟨i,rfl⟩,by omega⟩
      exact (by simpa only [permitted,hi,ite_false] using allows i : c ∉ consumed es) (contains twice)
  refine ⟨es,by simp [es,names,ds,p],full,⟨rowND,keyND⟩,(reserved_model shape full).mpr ⟨pick,valid.1,allows,inject⟩,?_⟩
  intro e seen
  let i : At q := ⟨e.1.1,rows e seen _ (by simp)⟩
  let j : At q := ⟨e.2.1,rows e seen _ (by simp)⟩
  exact ⟨i,j,rfl,rfl,(describes seen).2.2.2.1 i rfl,(describes seen).2.2.2.2 j rfl⟩

theorem realized_twice {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) {e : Pair} (eligible : e ∈ pool q) (hit : Realized pick e) :
    key e ∈ doubled (system q shape) pick := by
  obtain ⟨i,j,hi,hj,ai,aj⟩ := hit
  have different : i ≠ j := fun eq => Nat.ne_of_lt (pool_exact.mp eligible).2.2.1 (hi.symm.trans
    ((congrArg Fin.val eq).trans hj))
  have one : (pick i).2 = key e := congrArg Prod.snd ai
  have two : (pick j).2 = key e := (congrArg Prod.snd aj).trans (pool_exact.mp eligible).2.2.2.1.symm
  let p := system q shape
  have double : 1 < (fiber p pick (key e)).card := Finset.one_lt_card_iff.mpr
    ⟨i,j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩,different⟩
  have bound : (fiber p pick (key e)).card ≤ 2 := at_most_two_per_class shape valid _
  have count : (fiber p pick (key e)).card = 2 := by omega
  exact Finset.mem_filter.mpr ⟨(mem_used p).mpr ⟨i,one⟩,count⟩

theorem extract_plan_scoped {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) (scope : List Nat)
    (covers : ∀ i : At q, (pick i).2 ∈ doubled (system q shape) pick → i.val ∈ scope) :
    ∃ es : Plan, es.length = (doubled (system q shape) pick).card ∧ es ⊆ pool q ∧ Clean es ∧
      Matchable (reserved q es) ∧ ∀ e ∈ es, e.1.1 ∈ scope ∧ e.2.1 ∈ scope := by
  obtain ⟨es,size,sub,clean,matched,each⟩ := extract_plan_realized shape valid
  refine ⟨es,size,sub,clean,matched,fun e seen => ?_⟩
  obtain ⟨i,j,hi,hj,ai,aj⟩ := each e seen
  have repeated := realized_twice shape valid (sub seen) (each e seen)
  have one : (pick i).2 = key e := congrArg Prod.snd ai
  have two : (pick j).2 = key e := (congrArg Prod.snd aj).trans (pool_exact.mp (sub seen)).2.2.2.1.symm
  exact ⟨hi ▸ covers i (one.symm ▸ repeated),hj ▸ covers j (two.symm ▸ repeated)⟩

theorem extract_plan {q : Input} (shape : Shape q) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) :
    ∃ es : Plan, es.length = (doubled (system q shape) pick).card ∧ es ⊆ pool q ∧ Clean es ∧
      Matchable (reserved q es) := by
  obtain ⟨es,size,contained,clean,matchable,_⟩ := extract_plan_scoped shape valid
    (List.range q.1.1.length) (fun i _ => List.mem_range.mpr i.isLt)
  exact ⟨es,size,contained,clean,matchable⟩

def guesses (es : List Pair) : Nat → List Plan
  | 0 => [[]]
  | d+1 => let tails := guesses es d
    es.flatMap (fun e => tails.map (e :: ·))

theorem guesses_exact {es : List Pair} {d : Nat} {plan : Plan} :
    plan ∈ guesses es d ↔ plan.length = d ∧ plan ⊆ es := by
  induction d generalizing plan with
  | zero => cases plan <;> simp [guesses]
  | succ n ih =>
    cases plan with
    | nil => simp [guesses]
    | cons e tail =>
      simp only [guesses,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨x,seen,t,there,rfl,rfl⟩
        obtain ⟨length,sub⟩ := ih.mp there
        exact ⟨length,List.cons_subset.mpr ⟨seen,sub⟩⟩
      · rintro ⟨length,sub⟩
        exact ⟨e,(List.cons_subset.mp sub).1,tail,ih.mpr ⟨length,(List.cons_subset.mp sub).2⟩,rfl,rfl⟩

theorem guesses_count (es : List Pair) (d : Nat) : (guesses es d).length = es.length ^ d := by
  induction d with
  | zero => simp [guesses]
  | succ d ih => simp [guesses,List.length_flatMap,List.map_const',ih,pow_succ,Nat.mul_comm]

def testPlan (q : Input) (es : Plan) : Bool := clean es && decideMatch (reserved q es)

def searchWith (q : Input) (all : List Pair) (d : Nat) : Bool :=
  if all.length < d then false else (guesses all d).any (testPlan q)

def search (q : Input) (d : Nat) : Bool := searchWith q (pool q) d

theorem searchWith_exact (q : Input) (all : List Pair) (d : Nat) :
    searchWith q all d = true ↔ ∃ es, es.length = d ∧ es ⊆ all ∧ Clean es ∧ Matchable (reserved q es) := by
  unfold searchWith
  split
  · rename_i insufficient
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨es,length,sub,clean,_⟩
    have capacity := (List.Nodup.of_map key clean.2).length_le_of_subset sub
    exact Nat.not_le_of_lt insufficient (length ▸ capacity)
  · simp only [List.any_eq_true,testPlan,Bool.and_eq_true,clean_exact,decideMatch_exact,guesses_exact]
    tauto

theorem search_exact {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card) :
    search q (q.1.1.length - m.colors.card) = true ↔ HasTransversal q.1 := by
  rw [search,searchWith_exact]
  constructor
  · rintro ⟨es,_,sub,clean,solution⟩
    exact reserve_sound shape sub clean solution
  · intro sat
    obtain ⟨pick,valid,minimum⟩ := (minimum_exceptions shape sat m largest).1
    obtain ⟨es,length,sub,clean,matched⟩ := extract_plan shape valid
    exact ⟨es,length.trans minimum,sub,clean,matched⟩

def solve (cap : Nat) (q : Input) : Option Bool := (measure q cap).map (search q)

theorem solve_exact {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ m' : Matching (system q shape), m'.colors.card ≤ m.colors.card) (cap : Nat) :
    (solve cap q).isSome = decide (q.1.1.length - m.colors.card ≤ cap) ∧
      ∀ b, solve cap q = some b → (b = true ↔ HasTransversal q.1) := by
  let d := q.1.1.length - m.colors.card
  by_cases within : d ≤ cap
  · have hit : solve cap q = some (search q d) := by simp [solve,measure_exact shape m largest,within,d]
    have permittedCount : decide (q.1.1.length - m.colors.card ≤ cap) = true := decide_eq_true within
    refine ⟨?_,?_⟩
    · rw [hit]
      exact permittedCount.symm
    · intro b answer
      rw [hit,Option.some.injEq] at answer
      subst b
      exact search_exact shape m largest
  · have miss : solve cap q = none := by simp [solve,measure_exact shape m largest,within,d]
    simp [miss,within,d]

theorem solve_sound {q : Input} (shape : Shape q) {cap : Nat} {b : Bool}
    (answer : solve cap q = some b) : b = true ↔ HasTransversal q.1 := by
  obtain ⟨m,largest⟩ := exists_maximum shape
  exact (solve_exact shape m largest cap).2 b answer

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit
