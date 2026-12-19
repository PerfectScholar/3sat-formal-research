import ResidualColourPaletteBoundary
import ResidualClosedComponentWords

namespace CanonicalResidual.ColourApexFold.PaletteBoundary

open Cslib.Logic.PL
open PalettePaths (slots)
open CrownSideRepair (boundary)
open SameScopeTrim (value)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

set_option maxHeartbeats 450000

def pinned (p : Input) (x : Nat) : Option Nat :=
  if x == p.2.1 then some 0 else if x == p.2.2.1 then some 1 else if x == base p then some 2
  else if adjacent p.1 x p.2.1 then some 1 else if adjacent p.1 x p.2.2.1 then some 0 else none

def free (p : Input) (ns : List Nat) : List Nat := ns.dedup.filter fun x => (pinned p x).isNone

def colourNumber (p : Input) (b : Bool) (x : Nat) : Nat := (pinned p x).getD b.toNat

def tint (n : Nat) : Colour := ⟨n%3,by omega⟩
def readPaint (p : Input) (a : Nat → Bool) (x : Nat) : Colour := tint (colourNumber p (a x) x)

theorem mem_free {p : Input} {ns : List Nat} {x : Nat} :
    x ∈ free p ns ↔ x ∈ ns ∧ pinned p x = none := by simp [free]

private theorem pin_small (p : Input) (x : Nat) (b : Bool) : colourNumber p b x < 3 := by
  unfold colourNumber pinned
  repeat' split
  all_goals cases b <;> decide

private theorem read_val (p : Input) (a : Nat → Bool) (x : Nat) :
    (readPaint p a x).val = colourNumber p (a x) x :=
  Nat.mod_eq_of_lt (pin_small p x (a x))

private theorem distinct_pins {p : Input} (tri : Triangle p) :
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ base p ∧ p.2.2.1 ≠ base p := by
  simpa [slots,base,and_assoc] using tri.distinct

theorem read_anchored {p : Input} (tri : Triangle p) (a : Nat → Bool) : Anchored p (readPaint p a) := by
  obtain ⟨ab,ac,bc⟩ := distinct_pins tri
  simp [Anchored,readPaint,colourNumber,pinned,tint,ab.symm,ac.symm,bc.symm]

private theorem listed_outer {p : Input} (tri : Triangle p) {x : Nat} (hx : x ∈ slots p.2) : x ∈ outer p :=
  mem_outer.mpr ⟨tri.listed hx,Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hx))⟩

theorem read_recovers_outer {p : Input} (tri : Triangle p) {c : Nat → Colour}
    (h0 : Anchored p c) (h1 : Proper (induce p.1 (outer p)) c) {x : Nat} (hx : x ∈ outer p) :
    readPaint p (fun v => c v == 1) x = c x := by
  apply Fin.ext
  rw [read_val]
  obtain ⟨ab,ac,bc⟩ := distinct_pins tri
  unfold colourNumber pinned
  by_cases f : x = p.2.1
  · simp [f,h0.1]
  by_cases t : x = p.2.2.1
  · simp [t,h0.2.1,ab.symm]
  by_cases z : x = base p
  · simp [z,h0.2.2,ac.symm,bc.symm]
  have other : x ∉ slots p.2 := by simpa [slots,base] using (show x ≠ p.2.1 ∧ x ≠ p.2.2.1 ∧ x ≠ p.2.2.2 from ⟨f,t,z⟩)
  have yes := outer_is_boolean tri h0 h1 hx other
  have onFirst : p.2.1 ∈ outer p := listed_outer tri List.mem_cons_self
  have onSecond : p.2.2.1 ∈ outer p := listed_outer tri (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [beq_iff_eq,f,t,z,ite_false]
  by_cases ef : adjacent p.1 x p.2.1 = true
  · have diff := h1 _ hx _ onFirst ((induced_adjacent hx onFirst).trans ef)
    have one := yes.resolve_left (fun eq => diff (eq.trans h0.1.symm))
    simp [ef,one]
  · by_cases et : adjacent p.1 x p.2.2.1 = true
    · have diff := h1 _ hx _ onSecond ((induced_adjacent hx onSecond).trans et)
      have zero := yes.resolve_right (fun eq => diff (eq.trans h0.2.1.symm))
      simp [ef,et,zero]
    · rcases yes with zero | one
      · simp [ef,et,zero]
      · simp [ef,et,one]

private theorem colour_congr {p : Input} {a b : Nat → Bool} {ns : List Nat} {x : Nat}
    (eq : ∀ v ∈ free p ns,a v = b v) (hx : x ∈ ns) :
    colourNumber p (a x) x = colourNumber p (b x) x := by
  cases h : pinned p x with
  | none => rw [eq x (mem_free.mpr ⟨hx,h⟩)]
  | some n => simp [colourNumber,h]

def block (ns : List Nat) (w : List Bool) : Clause Nat := ns.map fun x => (x,!(value ns w x))

def denyRows (k : Nat) (ns : List Nat) (test : List Bool → Bool) : CNF Nat :=
  ((assignments k ns).filter fun w => !(test w)).map (block ns)

private theorem block_exact (ns : List Nat) (w : List Bool) (a : Nat → Bool) :
    (block ns w).eval a = true ↔ ∃ v ∈ ns,a v ≠ value ns w v := by
  simp only [block,Clause.eval,List.any_eq_true,List.mem_map]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,ok⟩
    exact ⟨v,hv,by simpa [Literal.eval,Bool.eq_not] using ok⟩
  · rintro ⟨v,hv,diff⟩
    exact ⟨_,⟨v,hv,rfl⟩,by simpa [Literal.eval,Bool.eq_not] using diff⟩

private theorem value_tabulate (ns : List Nat) (a : Nat → Bool) {v : Nat} (hv : v ∈ ns) :
    value ns (ns.map a) v = a v := by simp [value,List.idxOf_lt_length_iff.2 hv]

theorem deny_rows_exact {k : Nat} {ns : List Nat} (fits : ns.length ≤ k) (test : List Bool → Bool)
    (stable : ∀ w z, (∀ x ∈ ns,value ns w x = value ns z x) → test w = test z) (a : Nat → Bool) :
    (denyRows k ns test).eval a = true ↔ test (ns.map a) = true := by
  classical
  constructor
  · intro solved
    by_contra bad
    have word : ns.map a ∈ assignments k ns := by
      rw [assignments_of_fits fits,mem_bitWords,List.length_map]
    have denied : block ns (ns.map a) ∈ denyRows k ns test :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨word,by simpa using bad⟩)
    obtain ⟨v,hv,off⟩ := (block_exact ..).mp ((CNF.eval_eq_true_iff ..).mp solved _ denied)
    exact off (value_tabulate ns a hv).symm
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c listed
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp listed
    apply (block_exact ..).mpr
    by_contra bad
    have agrees (v : Nat) (hv : v ∈ ns) : value ns w v = value ns (ns.map a) v := by
      rw [value_tabulate ns a hv]
      exact (not_ne_iff.mp (fun off => bad ⟨v,hv,off⟩)).symm
    have rejected : test w = false := by simpa using (List.mem_filter.mp hw).2
    exact Bool.false_ne_true (rejected.symm.trans ((stable _ _ agrees).trans good))

def colourWords : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => [0,1,2].flatMap fun c => (colourWords n).map (c :: ·)

theorem colour_words_spec (n : Nat) (w : List Nat) :
    w ∈ colourWords n ↔ w.length = n ∧ ∀ x ∈ w,x < 3 := by
  induction n generalizing w with
  | zero => cases w <;> simp [colourWords]
  | succ n ih =>
    cases w with
    | nil => simp [colourWords]
    | cons x tail =>
      simp only [colourWords,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,Nat.add_right_cancel_iff,ih]
      constructor
      · rintro ⟨v,hv,u,⟨len,good⟩,rfl,rfl⟩
        refine ⟨len,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | yes
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
          rcases hv with rfl | rfl | rfl <;> decide
        · exact good y yes
      · rintro ⟨len,range⟩
        have xSmall := range x List.mem_cons_self
        have hv : x ∈ [0,1,2] := by interval_cases x <;> simp
        exact ⟨x,hv,tail,⟨len,fun y hy => range y (List.mem_cons_of_mem _ hy)⟩,rfl,rfl⟩

def colourTable (cap : Nat) : List (List (List Nat)) := (List.range (cap+1)).map colourWords
def guesses (cap : Nat) (r : List Nat) : List (List Nat) := (colourTable cap)[r.length]?.getD []

theorem guesses_exact {cap : Nat} {r : List Nat} (fit : r.length ≤ cap) :
    guesses cap r = colourWords r.length := by
  have len : r.length < (colourTable cap).length := by simpa [colourTable] using Nat.lt_succ_of_le fit
  rw [guesses,← List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ len]
  simp [colourTable]

def colourAt (r w : List Nat) (x : Nat) : Nat := w[r.idxOf x]?.getD 0

def localColour (p : Input) (r w : List Nat) (a : Nat → Bool) (x : Nat) : Nat :=
  if r.contains x then colourAt r w x else colourNumber p (a x) x

def edgeGood (read : Nat → Nat) (e : Edge) : Bool := read e.1 != read e.2
def regionGood (m : Nat) (p : Input) (r : List Nat) (a : Nat → Bool) : Bool :=
  let es := (localGraph p r).2
  (guesses m r).any fun w => es.all (edgeGood (localColour p r w a))

def edgeRows (p : Input) (e : Edge) : CNF Nat :=
  let ns := free p [e.1,e.2]
  denyRows 2 ns (fun w => edgeGood (fun v => colourNumber p (value ns w v) v) e)

def regionRows (m k : Nat) (p : Input) (r : List Nat) : CNF Nat :=
  let ns := free p (boundary p.1 r)
  denyRows k ns (fun w => regionGood m p r (value ns w))

def compiled (m k : Nat) (p : Input) : CNF Nat :=
  ((induce p.1 (outer p)).2.flatMap (edgeRows p)) ++ (pieces p).flatMap (regionRows m k p)

private theorem deny_rows_vars {k : Nat} {ns : List Nat} {test : List Bool → Bool} :
    (denyRows k ns test).vars ⊆ ns := by
  intro x hx
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hx
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hl
  have same : v = x := congrArg Prod.fst eq
  exact same ▸ hv

theorem compiled_vars_free_outer {m k : Nat} {p : Input} : (compiled m k p).vars ⊆ free p (outer p) := by
  intro x hx
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp hx
  rcases List.mem_append.mp hc with outside | inside
  · obtain ⟨e,he,hrows⟩ := List.mem_flatMap.mp outside
    have seen : x ∈ free p [e.1,e.2] :=
      deny_rows_vars (CNF.mem_vars.mpr ⟨c,hrows,b,hl⟩)
    obtain ⟨endPoint,notPinned⟩ := mem_free.mp seen
    obtain ⟨first,second⟩ := OnePortPeel.induced_scope p.1 (outer p) e he
    exact mem_free.mpr ⟨(List.mem_pair.mp endPoint).elim (fun h => h.symm ▸ first) (fun h => h.symm ▸ second),notPinned⟩
  · obtain ⟨r,hr,hrows⟩ := List.mem_flatMap.mp inside
    have seen : x ∈ free p (boundary p.1 r) :=
      deny_rows_vars (CNF.mem_vars.mpr ⟨c,hrows,b,hl⟩)
    obtain ⟨onBorder,notPinned⟩ := mem_free.mp seen
    exact mem_free.mpr ⟨boundary_is_outer hr onBorder,notPinned⟩

def capacity (m k : Nat) (p : Input) (r : List Nat) : Bool :=
  decide (r.length ≤ m) && decide ((free p (boundary p.1 r)).length ≤ k)

def compile (m k : Nat) (p : Input) : Option (CNF Nat) :=
  if graphTriangle p && (pieces p).all (capacity m k p) then some (compiled m k p) else none

private theorem colour_at_tabulate (r : List Nat) (a : Nat → Colour) {x : Nat} (hx : x ∈ r) :
    colourAt r (r.map (fun v => (a v).val)) x = (a x).val :=
  by simp [colourAt,List.idxOf_lt_length_iff.2 hx]

private theorem local_range (p : Input) (r w : List Nat) (a : Nat → Bool) (x : Nat)
    (valid : ∀ y ∈ w,y < 3) : localColour p r w a x < 3 := by
  unfold localColour
  split
  · cases h : w[r.idxOf x]? with
    | none => simp [colourAt,h]
    | some y => simpa [colourAt,h] using valid y (List.mem_of_getElem? h)
  · exact pin_small p x (a x)

private theorem range_tint {n m : Nat} (a : n < 3) (b : m < 3) : tint n ≠ tint m ↔ n ≠ m := by
  simp only [ne_eq,Fin.ext_iff,tint,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

private theorem proper_edges {g : Graph} {c : Nat → Colour} (scope : PairQuotient.ScopedEdges g) :
    Proper g c ↔ ∀ e ∈ g.2,c e.1 ≠ c e.2 := by
  constructor
  · intro all e he
    exact all _ (scope _ he).1 _ (scope _ he).2 (adjacent_iff.mpr (.inl he))
  · intro all x _ y _ edge
    exact (adjacent_iff.mp edge).elim (all (x,y)) (fun hit => (all (y,x) hit).symm)

private theorem region_good_exact (m : Nat) {p : Input} {r : List Nat} (fits : r.length ≤ m)
    (a : Nat → Bool) : regionGood m p r a = true ↔ Extends p r (readPaint p a) := by
  have scope : PairQuotient.ScopedEdges (localGraph p r) := OnePortPeel.induced_scope _ _
  constructor
  · intro ok
    obtain ⟨w,listed,checked⟩ := List.any_eq_true.mp ok
    rw [guesses_exact fits] at listed
    have range := (colour_words_spec _ _).mp listed |>.2
    let result (x : Nat) := tint (localColour p r w a x)
    refine ⟨result,(proper_edges scope).mpr ?_,?_⟩
    · intro e he
      exact (range_tint (local_range p r w a e.1 range) (local_range p r w a e.2 range)).mpr
        (bne_iff_ne.mp (List.all_eq_true.mp checked e he))
    · intro x hx
      have no : x ∉ r := (CrownSideRepair.mem_boundary.mp hx).2.1
      simp [result,localColour,readPaint,no]
  · rintro ⟨c,good,agree⟩
    let w := r.map (fun v => (c v).val)
    have valid : w ∈ guesses m r := by
      rw [guesses_exact fits,colour_words_spec]
      refine ⟨List.length_map _,?_⟩
      rintro x hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      exact (c v).isLt
    have reads (x : Nat) (hx : x ∈ (localGraph p r).1) : localColour p r w a x = (c x).val := by
      by_cases live : x ∈ r
      · simpa [localColour,live,w] using colour_at_tabulate r c live
      · have hb := (List.mem_append.mp hx).resolve_left live
        simp only [localColour,List.contains_iff_mem,live,ite_false]
        exact (read_val p a x).symm.trans (congrArg Fin.val (agree x hb).symm)
    refine List.any_eq_true.mpr ⟨w,valid,List.all_eq_true.mpr ?_⟩
    intro e he
    have differs := (proper_edges scope).mp good e he
    rw [edgeGood,reads _ (scope _ he).1,reads _ (scope _ he).2]
    exact bne_iff_ne.mpr (fun eq => differs (Fin.ext eq))

private theorem region_congr (m : Nat) {p : Input} {r : List Nat} {a b : Nat → Bool}
    (eq : ∀ x ∈ free p (boundary p.1 r),a x = b x) : regionGood m p r a = regionGood m p r b := by
  have each (w : List Nat) {x : Nat} (hx : x ∈ (localGraph p r).1) :
      localColour p r w a x = localColour p r w b x := by
    unfold localColour
    split
    · rfl
    · rename_i away
      exact colour_congr eq ((List.mem_append.mp hx).resolve_left
        (fun live => away (List.contains_iff_mem.mpr live)))
  unfold regionGood
  apply List.any_congr rfl
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have agree (e : Edge) (he : e ∈ (localGraph p r).2) :
      edgeGood (localColour p r w a) e = edgeGood (localColour p r w b) e := by
    obtain ⟨u,v⟩ := OnePortPeel.induced_scope p.1 (r ++ boundary p.1 r) e he
    rw [edgeGood,edgeGood,each w u,each w v]
  exact ⟨fun h e he => (agree e he).symm.trans (h e he),fun h e he => (agree e he).trans (h e he)⟩

private theorem eval_edge_rows (p : Input) (a : Nat → Bool) (e : Edge) :
    (edgeRows p e).eval a = true ↔ readPaint p a e.1 ≠ readPaint p a e.2 := by
  let ns := free p [e.1,e.2]
  have bound : ns.length ≤ 2 := (List.length_filter_le _ _).trans (List.dedup_sublist _).length_le
  have stable : ∀ w z, (∀ x ∈ ns,value ns w x = value ns z x) →
      edgeGood (fun v => colourNumber p (value ns w v) v) e = edgeGood (fun v => colourNumber p (value ns z v) v) e := by
    intro w z eq
    rw [edgeGood,edgeGood,colour_congr eq (x := e.1) List.mem_cons_self,
      colour_congr eq (x := e.2) (List.mem_cons_of_mem _ List.mem_cons_self)]
  change (denyRows 2 ns _).eval a = true ↔ _
  rw [deny_rows_exact bound _ stable,edgeGood,bne_iff_ne]
  have tabulates (x : Nat) (hx : x ∈ ([e.1,e.2] : List Nat)) :
      colourNumber p (value ns (ns.map a) x) x = colourNumber p (a x) x :=
    colour_congr (fun _ => value_tabulate ns a) hx
  rw [tabulates _ List.mem_cons_self,tabulates _ (List.mem_cons_of_mem _ List.mem_cons_self)]
  exact (range_tint (pin_small p e.1 (a e.1)) (pin_small p e.2 (a e.2))).symm

private theorem eval_region_rows (m k : Nat) (p : Input) (a : Nat → Bool) (r : List Nat)
    (fits : capacity m k p r = true) : (regionRows m k p r).eval a = true ↔ Extends p r (readPaint p a) := by
  let ns := free p (boundary p.1 r)
  obtain ⟨size,width⟩ := Bool.and_eq_true_iff.mp fits
  change (denyRows k ns _).eval a = true ↔ _
  rw [deny_rows_exact (of_decide_eq_true width) _ (fun _ _ h => region_congr m h),
    region_congr m (fun _ => value_tabulate ns a)]
  exact region_good_exact m (of_decide_eq_true size) a

theorem region_rows_exact (m k : Nat) (p : Input) (a : Nat → Bool) (r : List Nat)
    (fits : capacity m k p r = true) :
    (regionRows m k p r).eval a = true ↔ Extends p r (readPaint p a) :=
  eval_region_rows m k p a r fits

private theorem eval_flat_map {A : Type} (xs : List A) (rows : A → CNF Nat) (a : Nat → Bool) :
    CNF.eval a (xs.flatMap rows) = true ↔ ∀ x ∈ xs,(rows x).eval a = true := by
  simp only [CNF.eval_eq_true_iff,List.mem_flatMap]
  exact ⟨fun h x hx c hc => h c ⟨x,hx,hc⟩,fun h c ⟨x,hx,hc⟩ => h x hx c hc⟩

theorem compiled_exact {m k : Nat} {p : Input} (tri : Triangle p)
    (caps : ∀ r ∈ pieces p,capacity m k p r = true) (a : Nat → Bool) :
    (compiled m k p).eval a = true ↔ Factored p (readPaint p a) := by
  rw [compiled,CNF.eval_append,Bool.and_eq_true_iff,eval_flat_map,eval_flat_map]
  have edges : Proper (induce p.1 (outer p)) (readPaint p a) ↔
      ∀ e ∈ (induce p.1 (outer p)).2,(edgeRows p e).eval a = true :=
    (proper_edges (OnePortPeel.induced_scope _ _)).trans (by simp only [eval_edge_rows])
  exact ⟨fun ⟨outer,inner⟩ => ⟨read_anchored tri a,edges.mpr outer,fun r hr => (eval_region_rows _ _ _ _ _ (caps r hr)).mp (inner r hr)⟩,
    fun ⟨_,outer,inner⟩ => ⟨edges.mp outer,fun r hr => (eval_region_rows _ _ _ _ _ (caps r hr)).mpr (inner r hr)⟩⟩

theorem compile_exact {m k : Nat} {p : Input} {f : CNF Nat} (hit : compile m k p = some f) :
    f.Satisfiable ↔ Colourable p.1 3 := by
  unfold compile at hit
  split at hit
  next h =>
    obtain ⟨yes,cs⟩ := Bool.and_eq_true_iff.mp h
    have tri := triangle_test_exact.mp yes
    have caps := List.all_eq_true.mp cs
    have same := Option.some.inj hit
    subst f
    rw [colourable_factored tri]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨_,(compiled_exact tri caps a).mp ha⟩
    · rintro ⟨c,hc⟩
      let a (x : Nat) := c x == 1
      have restored {x : Nat} (hx : x ∈ outer p) : readPaint p a x = c x :=
        read_recovers_outer tri hc.1 hc.2.1 hx
      apply Exists.intro a
      apply (compiled_exact tri caps a).mpr
      refine ⟨read_anchored tri a,?_,?_⟩
      · intro x hx y hy edge
        rw [restored hx,restored hy]
        exact hc.2.1 _ hx _ hy edge
      · intro r hr
        obtain ⟨fill,ok,agree⟩ := hc.2.2 r hr
        exact ⟨fill,ok,fun x hx => (agree x hx).trans (restored (boundary_is_outer hr hx)).symm⟩
  next => contradiction

end CanonicalResidual.ColourApexFold.PaletteBoundary
