import ResidualWideRelativeHellyElimination

/-! Adding a shared color coordinate and three auxiliary vertices can stall both projection rules. -/
namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette

open Cslib.Logic.PL
open CompatibilityClosure (Domain)

def paint (c : Fin 4) (row : Clause Nat) : Clause Nat := (c.val,true) :: row

def copies (row : Clause Nat) : Domain := (List.finRange 4).map (paint · row)

def tone (row : Clause Nat) : Nat := (row.headD (0,false)).1

def auxiliary (i : Fin 3) : Vertex := (i.val,copies [])

def shade (v : Vertex) : Vertex := (v.1 + 3,v.2.flatMap copies)

def shaded (s : Board) : List Vertex :=
  (List.finRange 3).map auxiliary ++ s.1.map shade

def drop (e : Endpoint) : Endpoint := (e.1-3,e.2.tail)

def compatible (s : Board) (x y : Endpoint) : Bool :=
  if Decidable.decide (x.1 < 3) || Decidable.decide (y.1 < 3) then
    (x.1 == y.1) == (tone x.2 == tone y.2)
  else (tone x.2 == tone y.2) && allowed s (drop x) (drop y)

def catalog (s : Board) (pool : List Endpoint) : List Pair :=
  pool.flatMap fun x => (pool.filter (compatible s x)).map (x,·)

def pad (s : Board) : Board :=
  let vs := shaded s
  (vs,catalog s (endpoints vs))

def HasLive (s : Board) : Prop := ∀ v ∈ s.1,liveRows s v ≠ []

set_option maxHeartbeats 1400000

@[simp] theorem tone_paint (c : Fin 4) (r : Clause Nat) : tone (paint c r) = c.val := rfl

@[simp] theorem drop_paint (i : Nat) (c : Fin 4) (r : Clause Nat) :
    drop (i+3,paint c r) = (i,r) := by simp [drop,paint]

theorem copies_exact {row r : Clause Nat} : r ∈ copies row ↔ ∃ c : Fin 4,r = paint c row := by
  simp [copies,eq_comm]

theorem shaded_exact {s : Board} {v : Vertex} :
    v ∈ (pad s).1 ↔ (∃ i : Fin 3,v = auxiliary i) ∨ ∃ u ∈ s.1,v = shade u := by
  simp [pad,shaded,eq_comm]

theorem auxiliary_mem (s : Board) (i : Fin 3) : auxiliary i ∈ (pad s).1 :=
  shaded_exact.mpr (Or.inl ⟨i,rfl⟩)

theorem shade_mem {s : Board} {u : Vertex} (hu : u ∈ s.1) : shade u ∈ (pad s).1 :=
  shaded_exact.mpr (Or.inr ⟨u,hu,rfl⟩)

theorem pad_unique {s : Board} (unique : Unique s) : Unique (pad s) := by
  intro u hu v hv eq
  rcases shaded_exact.mp hu with ⟨i,rfl⟩ | ⟨x,hx,rfl⟩ <;>
    rcases shaded_exact.mp hv with ⟨j,rfl⟩ | ⟨y,hy,rfl⟩
  · exact congrArg auxiliary (Fin.ext eq)
  · change i.val = y.1+3 at eq
    omega
  · change x.1+3 = j.val at eq
    omega
  · change x.1+3 = y.1+3 at eq
    exact congrArg shade (unique x hx y hy (by omega))

private theorem allowed_swap (s : Board) (p q : Endpoint) : allowed s p q = allowed s q p := by
  simp only [allowed,Bool.and_comm]

theorem compatible_swap (s : Board) (x y : Endpoint) :
    compatible s x y = compatible s y x := by
  unfold compatible
  rw [Bool.or_comm (Decidable.decide (x.1 < 3)),BEq.comm (a := x.1),
    BEq.comm (a := tone x.2),allowed_swap]

theorem catalog_exact {s : Board} {pool : List Endpoint} {x y : Endpoint} :
    (x,y) ∈ catalog s pool ↔ x ∈ pool ∧ y ∈ pool ∧ compatible s x y = true := by
  constructor
  · intro h
    obtain ⟨u,hu,block⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp block
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hu,(List.mem_filter.mp hv).1,(List.mem_filter.mp hv).2⟩
  · rintro ⟨hx,hy,pass⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem (List.mem_filter.mpr ⟨hy,pass⟩)⟩

theorem edge_iff {s : Board} {u v : Vertex} (hu : u ∈ (pad s).1) (hv : v ∈ (pad s).1)
    {r t : Clause Nat} (hr : r ∈ u.2) (ht : t ∈ v.2) :
    ((u.1,r),(v.1,t)) ∈ (pad s).2 ↔ compatible s (u.1,r) (v.1,t) = true := by
  exact catalog_exact.trans (and_iff_right
    (List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hr⟩) |>.trans
      (and_iff_right (List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem ht⟩)))

theorem allowed_iff {s : Board} {u v : Vertex} (hu : u ∈ (pad s).1) (hv : v ∈ (pad s).1)
    {r t : Clause Nat} (hr : r ∈ u.2) (ht : t ∈ v.2) :
    allowed (pad s) (u.1,r) (v.1,t) = true ↔ compatible s (u.1,r) (v.1,t) = true := by
  rw [allowed_exact,edge_iff hu hv hr ht,edge_iff hv hu ht hr,compatible_swap s (v.1,t)]
  exact and_self_iff

theorem shade_row {v : Vertex} {r : Clause Nat} (hr : r ∈ v.2) (c : Fin 4) :
    paint c r ∈ (shade v).2 :=
  List.mem_flatMap.mpr ⟨r,hr,copies_exact.mpr ⟨c,rfl⟩⟩

private theorem shade_row_read {v : Vertex} {q : Clause Nat} (hq : q ∈ (shade v).2) :
    q.tail ∈ v.2 := by
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp hq
  obtain ⟨c,rfl⟩ := copies_exact.mp hs
  exact hr

theorem color_rows {s : Board} (live : HasLive s) {v : Vertex} (seen : v ∈ (pad s).1) :
    ∃ row : Fin 4 → Clause Nat,∀ c, row c ∈ liveRows (pad s) v ∧ tone (row c) = c.val := by
  rcases shaded_exact.mp seen with ⟨i,rfl⟩ | ⟨u,hu,rfl⟩
  · refine ⟨fun c => paint c [],fun c => ⟨live_exact.mpr ⟨copies_exact.mpr ⟨c,rfl⟩,?_⟩,rfl⟩⟩
    apply (allowed_iff seen seen (copies_exact.mpr ⟨c,rfl⟩) (copies_exact.mpr ⟨c,rfl⟩)).mpr
    simp [compatible,auxiliary,i.isLt]
  · obtain ⟨base,hbase⟩ := List.exists_mem_of_ne_nil _ (live _ hu)
    obtain ⟨inRows,self⟩ := live_exact.mp hbase
    refine ⟨fun c => paint c base,fun c => ⟨live_exact.mpr ⟨shade_row inRows c,?_⟩,rfl⟩⟩
    apply (allowed_iff seen seen (shade_row inRows c) (shade_row inRows c)).mpr
    have far : ¬u.1+3 < 3 := by omega
    simpa [compatible,shade,far] using self

private theorem aux_distinct_connected {s : Board} (live : HasLive s) {v w : Vertex}
    (seen : v ∈ (pad s).1) (other : w ∈ (pad s).1) (diff : v.1 ≠ w.1)
    (touch : v.1 < 3 ∨ w.1 < 3) : w ∈ neighbors (pad s) v := by
  obtain ⟨vr,colorsV⟩ := color_rows live seen
  obtain ⟨wr,colorsW⟩ := color_rows live other
  obtain ⟨v0,eqv⟩ := colorsV 0
  obtain ⟨w0,eqw⟩ := colorsW 0
  have apart : compatible s (v.1,vr 0) (w.1,wr 0) = false := by
    have near : (Decidable.decide (v.1 < 3) || Decidable.decide (w.1 < 3)) = true := by simpa using touch
    simp [compatible,near,diff,eqv,eqw]
  have blocked : allowed (pad s) (v.1,vr 0) (w.1,wr 0) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have permitted := (allowed_iff seen other (live_exact.mp v0).1 (live_exact.mp w0).1).mp yes
    simp [apart] at permitted
  exact neighbor_exact.mpr ⟨others_exact.mpr ⟨other,Ne.symm diff⟩,
    List.any_eq_true.mpr ⟨vr 0,v0,List.any_eq_true.mpr ⟨wr 0,w0,by simp [blocked]⟩⟩⟩

private theorem avoid_two (a b : Fin 4) : ∃ c : Fin 4,c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

theorem rejects_helly {s : Board} (live : HasLive s) {v : Vertex} (seen : v ∈ (pad s).1) :
    Helly.recognizable (pad s) v = false := by
  let w := auxiliary (if v.1 = 0 then 1 else 0)
  have present : w ∈ (pad s).1 := auxiliary_mem ..
  have small : w.1 < 3 := (if v.1 = 0 then (1 : Fin 3) else 0).isLt
  have diff : v.1 ≠ w.1 := by
    by_cases key : v.1 = 0 <;> simp [w,auxiliary,key]
  have near := aux_distinct_connected live seen present diff (Or.inr small)
  obtain ⟨choice,shades⟩ := color_rows live present
  obtain ⟨p,palette⟩ := color_rows live seen
  let endp (c : Fin 4) : Endpoint := (w.1,choice c)
  let family := (List.finRange 4).map endp
  have support (r : Clause Nat) (hr : r ∈ liveRows (pad s) v) (c : Fin 4) :
      Helly.supports (pad s) v r (endp c) = true ↔ tone r ≠ c.val := by
    have tests := allowed_iff seen present (live_exact.mp hr).1 (live_exact.mp (shades c).1).1
    have nearOr : (Decidable.decide (v.1 < 3) || Decidable.decide (w.1 < 3)) = true := by simp [small]
    change allowed (pad s) (v.1,r) (w.1,choice c) = true ↔ _
    rw [tests]
    simp [compatible,nearOr,diff,(shades c).2]
  apply Bool.eq_false_iff.mpr
  intro recognized
  have notEmpty : liveRows (pad s) v ≠ [] :=
    fun nil => List.not_mem_nil (nil ▸ (palette 0).1)
  have helly := Helly.common_of_scan notEmpty recognized
  have sub : ∀ e ∈ family,e ∈ Helly.supportFamily (pad s) v := by
    intro e he
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨used,ok⟩ := live_exact.mp (shades c).1
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨w,near,List.mem_map_of_mem used⟩,ok⟩
  have pairwise : Helly.PairwiseSupport (liveRows (pad s) v) (Helly.supports (pad s) v) family := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨c,ca,cb⟩ := avoid_two a b
    obtain ⟨hp,color⟩ := palette c
    refine ⟨p c,hp,fun e he => ?_⟩
    rcases List.mem_pair.mp he with rfl | rfl
    · exact (support _ hp _).mpr (by simpa [color,Fin.val_inj] using ca)
    · exact (support _ hp _).mpr (by simpa [color,Fin.val_inj] using cb)
  obtain ⟨r,hr,all⟩ := helly family sub pairwise
  have tol : tone r < 4 := by
    have base := (live_exact.mp hr).1
    rcases shaded_exact.mp seen with ⟨i,eq⟩ | ⟨u,_,eq⟩
    · rw [eq] at base
      obtain ⟨a,rfl⟩ := copies_exact.mp base
      exact a.isLt
    · rw [eq] at base
      obtain ⟨row,_,color⟩ := List.mem_flatMap.mp base
      obtain ⟨a,rfl⟩ := copies_exact.mp color
      exact a.isLt
  let chosen : Fin 4 := ⟨tone r,tol⟩
  have included : endp chosen ∈ family := List.mem_map_of_mem (List.mem_finRange chosen)
  exact (support r hr chosen).mp (all _ included) rfl

private theorem three_distinct {a b c : Vertex} {xs : List Vertex}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    2 < xs.length := by
  have unique : [a,b,c].Nodup := by simp [ab,ac,bc]
  have bound := unique.length_le_of_subset (l₂ := xs)
    (by intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl | rfl <;> assumption)
  exact bound

theorem degree_gt_two {s : Board} (live : HasLive s) (nonempty : s.1 ≠ [])
    {v : Vertex} (seen : v ∈ (pad s).1) : 2 < (neighbors (pad s) v).length := by
  have aux (i : Fin 3) (different : v.1 ≠ i.val) :
      auxiliary i ∈ neighbors (pad s) v :=
    aux_distinct_connected live seen (auxiliary_mem s _) different (Or.inr i.isLt)
  rcases shaded_exact.mp seen with ⟨i,rfl⟩ | ⟨u,_,rfl⟩
  · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ nonempty
    have ext : shade u ∈ neighbors (pad s) (auxiliary i) :=
      aux_distinct_connected live seen (shade_mem hu) (by simp [auxiliary,shade]; omega) (Or.inl i.isLt)
    have diff (j : Fin 3) : auxiliary j ≠ shade u := by
      intro eq
      have hk := congrArg Prod.fst eq
      change j.val = u.1+3 at hk
      omega
    fin_cases i
    · exact three_distinct (aux 1 (by decide)) (aux 2 (by decide)) ext (by decide) (diff 1) (diff 2)
    · exact three_distinct (aux 0 (by decide)) (aux 2 (by decide)) ext (by decide) (diff 0) (diff 2)
    · exact three_distinct (aux 0 (by decide)) (aux 1 (by decide)) ext (by decide) (diff 0) (diff 1)
  · exact three_distinct (aux 0 (by simp [shade])) (aux 1 (by simp [shade]))
      (aux 2 (by simp [shade])) (by decide) (by decide) (by decide)

theorem pad_live {s : Board} (live : HasLive s) : HasLive (pad s) := by
  intro v hv
  obtain ⟨rows,each⟩ := color_rows live hv
  exact fun nil => List.not_mem_nil (nil ▸ (each 0).1)

theorem pad_steps_stop {s : Board} (live : HasLive s) (nonempty : s.1 ≠ []) :
    step (pad s) = none ∧ Helly.step (pad s) = none := by
  have noSmall (v : Vertex) (hv : v ∈ (pad s).1) : eligible (pad s) v = false := by
    simpa [eligible] using Nat.not_le_of_lt (degree_gt_two live nonempty hv)
  have first : (pad s).1.find? (eligible (pad s)) = none :=
    List.find?_eq_none.mpr (fun v hv => by simp [noSmall v hv])
  have second : (pad s).1.find? (Helly.candidate (pad s)) = none :=
    List.find?_eq_none.mpr (fun v hv => by simp [Helly.candidate,noSmall v hv,rejects_helly live hv])
  simp [step,Helly.step,first,second]

theorem pad_inspect_unknown {s : Board} (live : HasLive s) : inspect (pad s) = none := by
  have alive : dead (pad s) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨v,hv,no⟩ := List.any_eq_true.mp hit
    exact pad_live live v hv (List.isEmpty_iff.mp no)
  have present : (pad s).1 ≠ [] :=
    fun nil => List.not_mem_nil (nil ▸ auxiliary_mem s 0)
  simp [inspect,alive,List.isEmpty_eq_false_iff.mpr present]

theorem pad_exact (s : Board) : Model (pad s) ↔ Model s := by
  constructor
  · rintro ⟨pick,rows,edges⟩
    let base (i : Nat) := (pick (i+3)).tail
    refine ⟨base,fun v hv => shade_row_read (rows (shade v) (shade_mem hv)),?_⟩
    intro u hu v hv
    have typed := (edge_iff (shade_mem hu) (shade_mem hv)
      (rows (shade u) (shade_mem hu)) (rows (shade v) (shade_mem hv))).mp
      (edges (shade u) (shade_mem hu) (shade v) (shade_mem hv))
    have uFar : ¬u.1+3 < 3 := by omega
    have vFar : ¬v.1+3 < 3 := by omega
    have both : (tone (pick (u.1+3)) == tone (pick (v.1+3))) &&
        allowed s (u.1,base u.1) (v.1,base v.1) = true := by
      simpa [shade,compatible,uFar,vFar,drop,base] using typed
    exact ((allowed_exact ..).mp (Bool.and_eq_true_iff.mp both).2).1
  · rintro ⟨base,rows,edges⟩
    let pick (i : Nat) := if h : i < 3 then paint ⟨i,by omega⟩ [] else paint 3 (base (i-3))
    have atAux (i : Fin 3) : pick (auxiliary i).1 = paint ⟨i.val,by omega⟩ [] := by
      simp [pick,auxiliary,i.isLt]
    have atShade (v : Vertex) : pick (shade v).1 = paint 3 (base v.1) := by
      have far : ¬v.1+3 < 3 := by omega
      simp [pick,shade,far]
    have ready (v : Vertex) (hv : v ∈ (pad s).1) : pick v.1 ∈ v.2 := by
      rcases shaded_exact.mp hv with ⟨i,rfl⟩ | ⟨u,hu,rfl⟩
      · rw [atAux]
        exact copies_exact.mpr ⟨_,rfl⟩
      · rw [atShade]
        exact shade_row (rows u hu) _
    refine ⟨pick,ready,?_⟩
    intro u hu v hv
    apply (edge_iff hu hv (ready u hu) (ready v hv)).mpr
    rcases shaded_exact.mp hu with ⟨i,rfl⟩ | ⟨x,hx,rfl⟩ <;>
      rcases shaded_exact.mp hv with ⟨j,rfl⟩ | ⟨y,hy,rfl⟩
    · rw [atAux,atAux]
      simp [compatible,auxiliary,i.isLt]
    · have far : i.val ≠ y.1+3 := by omega
      have color : i.val ≠ 3 := by omega
      rw [atAux,atShade]
      simp [compatible,auxiliary,shade,i.isLt,far,color]
    · have far : x.1+3 ≠ j.val := by omega
      have color : 3 ≠ j.val := by omega
      rw [atShade,atAux]
      simp [compatible,auxiliary,shade,j.isLt,far,color]
    · have xf : ¬x.1+3 < 3 := by omega
      have yf : ¬y.1+3 < 3 := by omega
      have ok := (allowed_exact ..).mpr ⟨edges x hx y hy,edges y hy x hx⟩
      rw [atShade,atShade]
      simpa [compatible,shade,xf,yf] using ok

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.Palette
