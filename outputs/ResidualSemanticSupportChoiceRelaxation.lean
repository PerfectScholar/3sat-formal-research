import ResidualSemanticSupportChoiceMatching

/-! Isolate a single compatible same-class pair without branching on the other rows. -/
namespace CanonicalResidual.SemanticSupport.ChoiceRelaxation

open Cslib.Logic.PL ProjectionWidth
open ChoicePair (Model Domain options offer allowed_initialized offer_mem)
open ChoiceMatching (Choice Tag Lists tags label at_zip read_zip rowColors)

abbrev Exception := Tag × Tag

def mismatch (table : CNF Nat) (x y : Tag) : Bool :=
  decide (x.1.1 < y.1.1) && !ChoiceMatching.checkPair table x y

def exceptions (table : CNF Nat) (ts : List Tag) : List Exception :=
  (ts.flatMap fun x => (ts.filter (mismatch table x)).map (x,·)).dedup

private theorem mem_exceptions {table : CNF Nat} {ts : List Tag} {x y : Tag} :
    (x,y) ∈ exceptions table ts ↔ x ∈ ts ∧ y ∈ ts ∧ mismatch table x y = true := by
  rw [exceptions,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,found⟩
    obtain ⟨b,hb,same⟩ := List.mem_map.mp found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨ha,List.mem_filter.mp hb⟩
  · rintro ⟨hx,hy,bad⟩
    exact ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,bad⟩)⟩

def Pair (a b x y : Choice) : Prop := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private theorem pair_symm (a b x y : Choice) : Pair a b x y ↔ Pair a b y x := by
  simp [Pair,or_comm,and_comm]

private theorem mismatch_iff {table : CNF Nat} {pool : List Choice} {x y : Choice} (order : x.1 < y.1) :
    mismatch table (x,label table pool x) (y,label table pool y) = true ↔
      ChoicePath.compatible table x.2 y.2 ≠ decide (label table pool x ≠ label table pool y) := by
  have different : x.1 ≠ y.1 := Nat.ne_of_lt order
  have normalize (u v : Choice) : (u != v) = decide (u ≠ v) := Bool.eq_iff_iff.mpr (by simp [bne_iff_ne])
  simp [mismatch,ChoiceMatching.checkPair,order,different,normalize]

structure Certificate (table : CNF Nat) (pool : List Choice) (e : Exception) : Prop where
  first : e.1.1 ∈ pool
  second : e.2.1 ∈ pool
  ordered : e.1.1.1 < e.2.1.1
  equalClass : label table pool e.1.1 = label table pool e.2.1
  firstClass : label table pool e.1.1 = e.1.2
  relation : ∀ x ∈ pool, ∀ y ∈ pool, x.1 ≠ y.1 →
    (ChoicePath.compatible table x.2 y.2 = true ↔
      label table pool x ≠ label table pool y ∨ Pair e.1.1 e.2.1 x y)

theorem certificate_of_exception {table : CNF Nat} {pool : List Choice} {e : Exception}
    (only : exceptions table (tags table pool) = [e]) (same : e.1.2 = e.2.2) : Certificate table pool e := by
  have listed : e ∈ exceptions table (tags table pool) := only.symm ▸ List.mem_cons_self
  have ⟨aUsed,bUsed,hit⟩ := mem_exceptions.mp listed
  obtain ⟨a,aLive,ae⟩ := List.mem_map.mp aUsed
  obtain ⟨b,bLive,be⟩ := List.mem_map.mp bUsed
  obtain ⟨left,right⟩ := Prod.mk.inj ae
  obtain ⟨other,otherClass⟩ := Prod.mk.inj be
  have order : a.1 < b.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1 |> fun h => by simpa [left,other] using h
  have equal : label table pool a = label table pool b := right.trans (same.trans otherClass.symm)
  have disagree (x y : Choice) (hx : x ∈ pool) (hy : y ∈ pool) (lt : x.1 < y.1) :
      (ChoicePath.compatible table x.2 y.2 ≠ decide (label table pool x ≠ label table pool y)) ↔ x = a ∧ y = b := by
    rw [← mismatch_iff lt]
    have pair : ((x,label table pool x),(y,label table pool y)) ∈ exceptions table (tags table pool) ↔
        mismatch table (x,label table pool x) (y,label table pool y) = true := by
      simp [mem_exceptions,tags,List.mem_map_of_mem hx,List.mem_map_of_mem hy]
    rw [← pair,only,List.mem_singleton,show e = ((a,label table pool a),(b,label table pool b)) from
      (Prod.ext ae be).symm]
    constructor
    · intro h
      exact ⟨congrArg (fun p : Exception => p.1.1) h,congrArg (fun p : Exception => p.2.1) h⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  have forward (x y : Choice) (hx : x ∈ pool) (hy : y ∈ pool) (lt : x.1 < y.1) :
      ChoicePath.compatible table x.2 y.2 = true ↔ label table pool x ≠ label table pool y ∨ Pair a b x y := by
    have switched := disagree x y hx hy lt
    have impossible : ¬ (x = b ∧ y = a) := by
      rintro ⟨rfl,rfl⟩
      omega
    by_cases endpoints : x = a ∧ y = b
    · obtain ⟨rfl,rfl⟩ := endpoints
      have actual := switched.mpr ⟨rfl,rfl⟩
      simp [equal] at actual
      simp [actual,Pair]
    · have actual := not_not.mp (fun h => endpoints (switched.mp h))
      simp [actual,Pair,endpoints,impossible]
  refine ⟨left ▸ aLive,other ▸ bLive,by simpa [left,other] using order,
    by simpa [left,other] using equal,by simpa [left] using right,?_⟩
  intro x hx y hy apart
  rw [← left,← other]
  rcases lt_or_gt_of_ne apart with lt | gt
  · exact forward x y hx hy lt
  · rw [ChoiceLeaf.compatible_symm table x.2 y.2]
    exact (forward y x hy hx gt).trans (or_congr ne_comm (pair_symm a b y x))

abbrev Pick (rows : CNF Nat) := Fin rows.length → BinaryAffine.Lit

def selected {rows : CNF Nat} (w : Pick rows) (i : Fin rows.length) : Choice := (i.val,w i)

def Available (rows : CNF Nat) (w : Pick rows) : Prop := ∀ i, w i ∈ rows[i.val]

theorem model_iff_picks (table : CNF Nat) (rows : CNF Nat) :
    Model (rows.zipIdx,ChoicePair.initialRelation table (options rows.zipIdx)) ↔
      ∃ w : Pick rows, Available rows w ∧ ∀ i j, i ≠ j → ChoicePath.compatible table (w i) (w j) = true := by
  let pool := options rows.zipIdx
  constructor
  · rintro ⟨value,member,links⟩
    let w : Pick rows := fun i => value i.val
    refine ⟨w,fun i => member _ (at_zip rows i),fun i j diff => ?_⟩
    have paired := links _ (at_zip rows i) _ (at_zip rows j) (fun h => diff (Fin.ext h))
    exact ((allowed_initialized table pool _ _).mp paired).2.2
  · rintro ⟨w,member,links⟩
    let value (i : Nat) := if hi : i < rows.length then w ⟨i,hi⟩ else (0,false)
    have used (d : Domain) (hd : d ∈ rows.zipIdx) : value d.2 ∈ d.1 := by
      obtain ⟨hi,eq⟩ := read_zip hd
      have atRow : value d.2 = w ⟨d.2,hi⟩ := by simp [value,hi]
      rw [atRow,← eq]
      exact member ⟨d.2,hi⟩
    refine ⟨value,used,fun a ha b hb diff => ?_⟩
    obtain ⟨ha',_⟩ := read_zip ha
    obtain ⟨hb',_⟩ := read_zip hb
    have paired : ChoicePath.compatible table (value a.2) (value b.2) = true := by
      simp only [value,dite_eq_left ha',dite_eq_left hb']
      exact links ⟨a.2,ha'⟩ ⟨b.2,hb'⟩ (fun h => diff (congrArg Fin.val h))
    exact (allowed_initialized table pool _ _).mpr ⟨offer_mem ha (used a ha),offer_mem hb (used b hb),paired⟩

private theorem selected_mem {rows : CNF Nat} {w : Pick rows} (h : Available rows w) (i : Fin rows.length) :
    selected w i ∈ options rows.zipIdx := offer_mem (at_zip rows i) (h i)

private theorem option_at {rows : CNF Nat} {x : Choice} (live : x ∈ options rows.zipIdx) :
    ∃ h : x.1 < rows.length, x.2 ∈ rows[x.1] := by
  obtain ⟨d,hd,items⟩ := List.mem_flatMap.mp live
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp items
  obtain ⟨h,eq⟩ := read_zip hd
  exact ⟨h,eq.symm ▸ hl⟩

private theorem realizes {rows : CNF Nat} {lists : Lists} (lengths : lists.length = rows.length)
    (color : Fin rows.length → BinaryAffine.Lit → Choice) (permits : Fin rows.length → BinaryAffine.Lit → Prop)
    (each : ∀ i c, c ∈ lists[i.val]'(lengths.symm ▸ i.isLt) ↔
      ∃ l ∈ rows[i.val], permits i l ∧ color i l = c) :
    ChoiceMatching.Matchable lists ↔ ∃ w : Pick rows, Available rows w ∧
      (∀ i, permits i (w i)) ∧ Function.Injective (fun i => color i (w i)) := by
  classical
  constructor
  · rintro ⟨c,injective,used⟩
    have witnesses (i : Fin rows.length) := (each i (c (Fin.cast lengths.symm i))).mp (used (Fin.cast lengths.symm i))
    let w (i : Fin rows.length) := Classical.choose (witnesses i)
    have spec (i : Fin rows.length) := Classical.choose_spec (witnesses i)
    refine ⟨w,fun i => (spec i).1,fun i => (spec i).2.1,?_⟩
    intro i j same
    have eq := injective ((spec i).2.2.symm.trans (same.trans (spec j).2.2))
    exact Fin.ext (congrArg (fun k : Fin lists.length => k.val) eq)
  · rintro ⟨w,used,permit,injective⟩
    let c (i : Fin lists.length) := color (Fin.cast lengths i) (w (Fin.cast lengths i))
    refine ⟨c,fun i j eq => Fin.ext (congrArg (fun k : Fin rows.length => k.val) (injective eq)),?_⟩
    intro i
    exact (each (Fin.cast lengths i) (c i)).mpr ⟨w (Fin.cast lengths i),used _,permit _,rfl⟩

def shift (c : Choice) : Choice := (c.1+1,c.2)

def pinnedRow (ts : List Tag) (e : Exception) (d : Domain) : List Choice :=
  if d.2 == e.1.1.1 then [(0,0,false)]
  else if d.2 == e.2.1.1 then [(0,0,true)]
  else ((rowColors ts d).filter (· != e.1.2)).map shift

def reserved (ts : List Tag) (rows : CNF Nat) (e : Exception) : Lists := rows.zipIdx.map (pinnedRow ts e)

private def assigned {rows : CNF Nat} (table : CNF Nat) (e : Exception) (i : Fin rows.length)
    (l : BinaryAffine.Lit) : Choice :=
  if i.val = e.1.1.1 then (0,0,false) else if i.val = e.2.1.1 then (0,0,true)
  else shift (label table (options rows.zipIdx) (i.val,l))

private def permitted {rows : CNF Nat} (table : CNF Nat) (e : Exception) (i : Fin rows.length)
    (l : BinaryAffine.Lit) : Prop :=
  if i.val = e.1.1.1 then l = e.1.1.2 else if i.val = e.2.1.1 then l = e.2.1.2
  else label table (options rows.zipIdx) (i.val,l) ≠ e.1.2

private theorem ordinary_exact {table : CNF Nat} {rows : CNF Nat} :
    ChoiceMatching.decideMatch (ChoiceMatching.lists (tags table (options rows.zipIdx)) rows.zipIdx) = true ↔
      ∃ w : Pick rows, Available rows w ∧ Function.Injective (fun i => label table (options rows.zipIdx) (selected w i)) := by
  rw [ChoiceMatching.decideMatch_exact]
  have size : (ChoiceMatching.lists (tags table (options rows.zipIdx)) rows.zipIdx).length = rows.length := by
    simp [ChoiceMatching.lists]
  have spec := realizes size (fun i l => label table (options rows.zipIdx) (i.val,l)) (fun _ _ => True)
  apply Iff.trans (spec ?_)
  · simp [selected]
  · intro i c
    simp only [ChoiceMatching.lists,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,true_and]
    exact ChoiceMatching.mark_mem (table := table) (at_zip rows i)

private theorem reserved_exact {table : CNF Nat} {rows : CNF Nat} {e : Exception}
    (cert : Certificate table (options rows.zipIdx) e) :
    ChoiceMatching.decideMatch (reserved (tags table (options rows.zipIdx)) rows e) = true ↔
      ∃ w : Pick rows, Available rows w ∧ (∀ i, permitted table e i (w i)) ∧
        Function.Injective (fun i => assigned table e i (w i)) := by
  rw [ChoiceMatching.decideMatch_exact]
  have size : (reserved (tags table (options rows.zipIdx)) rows e).length = rows.length := by simp [reserved]
  apply realizes size (assigned table e) (permitted table e)
  intro i c
  simp only [reserved,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  by_cases first : i.val = e.1.1.1
  · obtain ⟨_,live⟩ := option_at cert.first
    have inRow : e.1.1.2 ∈ rows[i.val] := by simpa [first] using live
    simp only [pinnedRow,permitted,assigned,beq_iff_eq,ite_eq_left first,List.mem_singleton]
    exact ⟨fun eq => ⟨_,inRow,rfl,eq.symm⟩,fun ⟨_,_,_,eq⟩ => eq.symm⟩
  · by_cases second : i.val = e.2.1.1
    · obtain ⟨_,live⟩ := option_at cert.second
      have inRow : e.2.1.2 ∈ rows[i.val] := by simpa [second] using live
      simp only [pinnedRow,permitted,assigned,beq_iff_eq,ite_eq_right first,ite_eq_left second,List.mem_singleton]
      exact ⟨fun eq => ⟨_,inRow,rfl,eq.symm⟩,fun ⟨_,_,_,eq⟩ => eq.symm⟩
    · simp only [pinnedRow,beq_iff_eq,ite_eq_right first,ite_eq_right second,List.mem_map,List.mem_filter,
        bne_iff_ne,permitted,assigned]
      constructor
      · rintro ⟨color,⟨member,apart⟩,rfl⟩
        obtain ⟨l,hl,eq⟩ := (ChoiceMatching.mark_mem (at_zip rows i)).mp member
        exact ⟨l,hl,eq.symm ▸ apart,congrArg shift eq⟩
      · rintro ⟨l,hl,apart,rfl⟩
        exact ⟨_,⟨(ChoiceMatching.mark_mem (at_zip rows i)).mpr ⟨l,hl,rfl⟩,apart⟩,rfl⟩

private theorem shift_injective : Function.Injective shift := by
  intro a b same
  apply Prod.ext
  · have n := congrArg Prod.fst same
    change a.1+1 = b.1+1 at n
    omega
  · have eq := congrArg (fun c : Choice => c.2) same
    exact eq

private def outside (e : Exception) (x : Choice) : Prop := x.1 ≠ e.1.1.1 ∧ x.1 ≠ e.2.1.1

private theorem pair_excluded {e : Exception} {x y : Choice} (hx : outside e x) : ¬ Pair e.1.1 e.2.1 x y := by
  rintro (⟨same,_⟩ | ⟨same,_⟩)
  · exact hx.1 (congrArg Prod.fst same)
  · exact hx.2 (congrArg Prod.fst same)

private theorem assigned_injective {table rows : CNF Nat} {e : Exception} {w : Pick rows}
    (distinct : ∀ i j, i ≠ j → outside e (selected w i) → outside e (selected w j) →
      label table (options rows.zipIdx) (selected w i) ≠ label table (options rows.zipIdx) (selected w j)) :
    Function.Injective (fun i => assigned table e i (w i)) := by
  intro i j same
  by_cases iA : i.val = e.1.1.1 <;> by_cases jA : j.val = e.1.1.1
  · exact Fin.ext (iA.trans jA.symm)
  · by_cases jB : j.val = e.2.1.1
    · have clash : ((0,0,false) : Choice) = (0,0,true) := by
        simpa only [assigned,ite_eq_left iA,ite_eq_right jA,ite_eq_left jB] using same
      cases clash
    · have clash := congrArg (fun c : Choice => c.1) same
      simp only [assigned,ite_eq_left iA,ite_eq_right jA,ite_eq_right jB,shift] at clash
      omega
  · by_cases iB : i.val = e.2.1.1
    · have clash : ((0,0,true) : Choice) = (0,0,false) := by
        simpa only [assigned,ite_eq_right iA,ite_eq_left jA,ite_eq_left iB] using same
      cases clash
    · have clash := congrArg (fun c : Choice => c.1) same
      simp only [assigned,ite_eq_right iA,ite_eq_right iB,ite_eq_left jA,shift] at clash
      omega
  · by_cases iB : i.val = e.2.1.1 <;> by_cases jB : j.val = e.2.1.1
    · exact Fin.ext (iB.trans jB.symm)
    · have clash := congrArg (fun c : Choice => c.1) same
      simp only [assigned,ite_eq_right iA,ite_eq_right jA,ite_eq_left iB,ite_eq_right jB,shift] at clash
      omega
    · have clash := congrArg (fun c : Choice => c.1) same
      simp only [assigned,ite_eq_right iA,ite_eq_right jA,ite_eq_right iB,ite_eq_left jB,shift] at clash
      omega
    · by_contra diff
      have color : shift (label table (options rows.zipIdx) (selected w i)) =
          shift (label table (options rows.zipIdx) (selected w j)) := by
        simpa only [assigned,ite_eq_right iA,ite_eq_right jA,ite_eq_right iB,ite_eq_right jB,selected] using same
      exact distinct i j diff ⟨iA,iB⟩ ⟨jA,jB⟩ (shift_injective color)

theorem two_matchings_exact {table rows : CNF Nat} {e : Exception}
    (cert : Certificate table (options rows.zipIdx) e) :
    (ChoiceMatching.decideMatch (ChoiceMatching.lists (tags table (options rows.zipIdx)) rows.zipIdx) ||
      ChoiceMatching.decideMatch (reserved (tags table (options rows.zipIdx)) rows e)) = true ↔
      Model (rows.zipIdx,ChoicePair.initialRelation table (options rows.zipIdx)) := by
  classical
  let pool := options rows.zipIdx
  let color := label table pool
  have classB : color e.2.1 = e.1.2 := cert.equalClass.symm.trans cert.firstClass
  rw [Bool.or_eq_true,ordinary_exact,reserved_exact cert,model_iff_picks]
  constructor
  · rintro (⟨w,valid,different⟩ | ⟨w,valid,permit,injective⟩)
    · refine ⟨w,valid,fun i j diff => ?_⟩
      exact (cert.relation _ (selected_mem valid i) _ (selected_mem valid j) (fun h => diff (Fin.ext h))).mpr
        (.inl (fun h => diff (different h)))
    · refine ⟨w,valid,fun i j diff => ?_⟩
      apply (cert.relation _ (selected_mem valid i) _ (selected_mem valid j) (fun h => diff (Fin.ext h))).mpr
      have inspect (k : Fin rows.length) :
          selected w k = e.1.1 ∨ selected w k = e.2.1 ∨
            (outside e (selected w k) ∧ color (selected w k) ≠ e.1.2) := by
        by_cases first : k.val = e.1.1.1
        · exact .inl (Prod.ext first (by simpa only [permitted,ite_eq_left first,selected] using permit k))
        by_cases second : k.val = e.2.1.1
        · exact .inr (.inl (Prod.ext second (by
            simpa only [permitted,ite_eq_right first,ite_eq_left second,selected] using permit k)))
        exact .inr (.inr ⟨⟨first,second⟩,by
          simpa only [permitted,ite_eq_right first,ite_eq_right second,color,pool,selected] using permit k⟩)
      have differentRows : (selected w i).1 ≠ (selected w j).1 := fun eq => diff (Fin.ext eq)
      rcases inspect i with iA | iB | ⟨⟨iA,iB⟩,iColor⟩ <;>
        rcases inspect j with jA | jB | ⟨⟨jA,jB⟩,jColor⟩
      · exact (differentRows (congrArg Prod.fst (iA.trans jA.symm))).elim
      · exact .inr (.inl ⟨iA,jB⟩)
      · exact .inl (fun eq => jColor (eq.symm.trans ((congrArg color iA).trans cert.firstClass)))
      · exact .inr (.inr ⟨iB,jA⟩)
      · exact (differentRows (congrArg Prod.fst (iB.trans jB.symm))).elim
      · exact .inl (fun eq => jColor (eq.symm.trans ((congrArg color iB).trans classB)))
      · exact .inl (fun eq => iColor (eq.trans ((congrArg color jA).trans cert.firstClass)))
      · exact .inl (fun eq => iColor (eq.trans ((congrArg color jB).trans classB)))
      · apply Or.inl
        intro eq
        apply diff
        apply injective
        change i.val ≠ e.1.1.1 at iA
        change i.val ≠ e.2.1.1 at iB
        change j.val ≠ e.1.1.1 at jA
        change j.val ≠ e.2.1.1 at jB
        simpa only [assigned,ite_eq_right iA,ite_eq_right iB,ite_eq_right jA,ite_eq_right jB,color,pool,selected]
          using congrArg shift eq
  · rintro ⟨w,valid,compatible⟩
    have localLaw (i j : Fin rows.length) (diff : i ≠ j) :
        color (selected w i) ≠ color (selected w j) ∨ Pair e.1.1 e.2.1 (selected w i) (selected w j) :=
      (cert.relation _ (selected_mem valid i) _ (selected_mem valid j) (fun h => diff (Fin.ext h))).mp
        (compatible i j diff)
    by_cases injective : Function.Injective (fun i => color (selected w i))
    · exact .inl ⟨w,valid,injective⟩
    have collision : ∃ i j : Fin rows.length, i ≠ j ∧ color (selected w i) = color (selected w j) := by
      by_contra impossible
      apply injective
      intro i j eq
      by_contra diff
      exact impossible ⟨i,j,diff,eq⟩
    obtain ⟨i,j,diff,eq⟩ := collision
    obtain ⟨a,b,atA,atB⟩ : ∃ a b : Fin rows.length, selected w a = e.1.1 ∧ selected w b = e.2.1 := by
      rcases (localLaw i j diff).resolve_left (not_not.mpr eq) with direct | flipped
      · exact ⟨i,j,direct⟩
      · exact ⟨j,i,flipped.2,flipped.1⟩
    have avoid (k : Fin rows.length) (off : outside e (selected w k)) : color (selected w k) ≠ e.1.2 := by
      have diff : k ≠ a := fun same => off.1 (congrArg Prod.fst (congrArg (selected w) same |>.trans atA))
      have h := (localLaw k a diff).resolve_right (pair_excluded off)
      exact fun eq => h (eq.trans (cert.firstClass.symm.trans (congrArg color atA).symm))
    refine .inr ⟨w,valid,fun k => ?_,assigned_injective (fun i j diff off _ =>
      (localLaw i j diff).resolve_right (pair_excluded off))⟩
    by_cases first : k.val = e.1.1.1
    · have same : k = a := Fin.ext (first.trans (congrArg Prod.fst atA).symm)
      unfold permitted
      rw [ite_eq_left first,same]
      have value := congrArg (fun c : Choice => c.2) atA
      exact value
    by_cases second : k.val = e.2.1.1
    · have same : k = b := Fin.ext (second.trans (congrArg Prod.fst atB).symm)
      unfold permitted
      rw [ite_eq_right first,ite_eq_left second,same]
      have value := congrArg (fun c : Choice => c.2) atB
      exact value
    exact by simpa only [permitted,ite_eq_right first,ite_eq_right second,color,pool,selected] using avoid k ⟨first,second⟩

def singleton (es : List Exception) : Option Exception := if es.length == 1 then es.head? else none

private theorem singleton_exact {es : List Exception} {e : Exception} : singleton es = some e ↔ es = [e] := by
  rcases es with _ | ⟨a,_ | ⟨b,tail⟩⟩ <;> simp [singleton]

def build (marked : List Tag) (rows : CNF Nat) (e : Exception) : Option (Lists × Lists) :=
  if e.1.2 == e.2.2 then some (ChoiceMatching.lists marked rows.zipIdx,reserved marked rows e) else none

def checked (table rows : CNF Nat) : Option (Lists × Lists) :=
  let marked := tags table (options rows.zipIdx)
  (singleton (exceptions table marked)).bind (build marked rows)

def attempt (table rows : CNF Nat) : Option Bool :=
  (checked table rows).map (fun p => ChoiceMatching.decideMatch p.1 || ChoiceMatching.decideMatch p.2)

theorem attempt_exact {table rows : CNF Nat} {b : Bool} (hit : attempt table rows = some b) :
    b = true ↔ Model (rows.zipIdx,ChoicePair.initialRelation table (options rows.zipIdx)) := by
  let marked := tags table (options rows.zipIdx)
  cases found : singleton (exceptions table marked) with
  | none => simp [attempt,checked,marked,found] at hit
  | some e =>
    by_cases same : e.1.2 = e.2.2
    · have result : (ChoiceMatching.decideMatch (ChoiceMatching.lists marked rows.zipIdx) ||
          ChoiceMatching.decideMatch (reserved marked rows e)) = b := by
        simpa [attempt,checked,build,marked,found,same] using hit
      rw [← result]
      exact two_matchings_exact (certificate_of_exception (singleton_exact.mp found) same)
    · simp [attempt,checked,build,marked,found,same] at hit

end CanonicalResidual.SemanticSupport.ChoiceRelaxation
