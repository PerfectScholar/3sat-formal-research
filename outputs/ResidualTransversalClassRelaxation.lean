import ResidualConflictTransversalNative

namespace CanonicalResidual.ConflictTransversal.ClassRelaxation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Color := Nat ⊕ Vertex
abbrev Labels := List (Vertex × Color)
abbrev Input := Instance Vertex × Labels

def HasColor (q : Input) (v : Vertex) (c : Color) : Prop := (v,c) ∈ q.2

def Exception (q : Input) (c : Color) (v w : Vertex) : Prop :=
  v ≠ w ∧ HasColor q v c ∧ HasColor q w c ∧ ¬ Adjacent q.1.2 v w

structure Shape (q : Input) : Prop where
  bounded : Bounded q.1
  labels_exact : ∀ v, v ∈ q.1.1.flatten ↔ ∃ c, HasColor q v c
  labels_unique : ∀ {v c d}, HasColor q v c → HasColor q v d → c = d
  within_class : ∀ {v w c d}, HasColor q v c → HasColor q w d → Adjacent q.1.2 v w → c = d
  one_exception : ∀ {c v w x y}, Exception q c v w → Exception q c x y →
    (v = x ∧ w = y) ∨ (v = y ∧ w = x)

theorem Shape.compatible_iff {q : Input} (h : Shape q) {c d : Color} {v w : Vertex}
    (left : HasColor q v c) (right : HasColor q w d) (different : v ≠ w) :
    ¬ Adjacent q.1.2 v w ↔ c ≠ d ∨ Exception q c v w := by
  constructor
  · intro allowed
    by_cases same : c = d
    · subst d
      exact Or.inr ⟨different,left,right,allowed⟩
    · exact Or.inl same
  · rintro (distinct | exception) edge
    · exact distinct (h.within_class left right edge)
    · exact exception.2.2.2 edge

theorem Shape.exceptions_disjoint {q : Input} (h : Shape q) {c d : Color} {v w x y : Vertex}
    (a : Exception q c v w) (b : Exception q d x y) (different : c ≠ d) :
    v ≠ x ∧ v ≠ y ∧ w ≠ x ∧ w ≠ y := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;> subst_vars
  · exact different (h.labels_unique a.2.1 b.2.1)
  · exact different (h.labels_unique a.2.1 b.2.2.1)
  · exact different (h.labels_unique a.2.2.1 b.2.1)
  · exact different (h.labels_unique a.2.2.1 b.2.2.1)

def opposite (a b : Site) : Bool := (a.2.1 == b.2.1) && (a.2.2 != b.2.2)

def color (ss : List Site) (s : Site) : Color :=
  if ss.any (opposite s) then Sum.inl s.2.1 else Sum.inr s.1

def labeled (f : CNF Nat) : Input :=
  (encode f,(sites f).map (fun s => (s.1,color (sites f) s)))

private theorem labeled_iff {f : CNF Nat} {v : Vertex} {c : Color} :
    HasColor (labeled f) v c ↔ ∃ s ∈ sites f, s.1 = v ∧ color (sites f) s = c := by
  simp only [HasColor,labeled,List.mem_map,Prod.mk.injEq]

private theorem sites_first_injective {f : CNF Nat} {s t : Site}
    (hs : s ∈ sites f) (ht : t ∈ sites f) (eq : s.1 = t.1) : s = t := by
  have left := site_iff.mp hs
  have right := site_iff.mp ht
  rw [eq] at left
  exact Prod.ext eq (Option.some.inj (left.symm.trans right))

private theorem blocks_has_site {f : CNF Nat} {v : Vertex} (hv : v ∈ (blocks f).flatten) :
    ∃ s ∈ sites f, s.1 = v := by
  obtain ⟨row,used,there⟩ := List.mem_flatten.mp hv
  obtain ⟨⟨r,i⟩,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨index,slot⟩ := block_iff.mp there
  have here : actual f v = some r[v.2] := by
    simp [actual,index,List.mem_zipIdx_iff_getElem?.mp hr,List.getElem?_eq_getElem slot]
  exact ⟨(v,r[v.2]),site_iff.mpr here,rfl⟩

private theorem opposite_iff {s t : Site} : opposite s t = true ↔
    s.2.1 = t.2.1 ∧ s.2.2 ≠ t.2.2 := by
  simp [opposite]

private theorem adjacent_iff {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f) :
    Adjacent (encode f).2 s.1 t.1 ↔ opposite s t = true := by
  have left := site_iff.mp hs
  have right := site_iff.mp ht
  rw [opposite_iff]
  constructor
  · rintro (forward | reverse)
    · obtain ⟨l,m,ls,mt,pos,neg,eq⟩ := edge_iff.mp forward
      obtain rfl := Option.some.inj (left.symm.trans ls)
      obtain rfl := Option.some.inj (right.symm.trans mt)
      exact ⟨eq,by simp [pos,neg]⟩
    · obtain ⟨l,m,lt,ms,pos,neg,eq⟩ := edge_iff.mp reverse
      obtain rfl := Option.some.inj (right.symm.trans lt)
      obtain rfl := Option.some.inj (left.symm.trans ms)
      exact ⟨eq.symm,by simp [pos,neg]⟩
  · rintro ⟨name,sign⟩
    cases a : s.2.2 <;> cases b : t.2.2
    · exact (sign (a.trans b.symm)).elim
    · exact Or.inr (edge_iff.mpr ⟨t.2,s.2,right,left,b,a,name.symm⟩)
    · exact Or.inl (edge_iff.mpr ⟨s.2,t.2,left,right,a,b,name⟩)
    · exact (sign (a.trans b.symm)).elim

private theorem color_of_adjacent {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (h : Adjacent (encode f).2 s.1 t.1) : color (sites f) s = color (sites f) t := by
  have opp := (adjacent_iff hs ht).mp h
  obtain ⟨same,oppSign⟩ := opposite_iff.mp opp
  have a := List.any_eq_true.mpr ⟨t,ht,opp⟩
  have b := List.any_eq_true.mpr ⟨s,hs,opposite_iff.mpr ⟨same.symm,Ne.symm oppSign⟩⟩
  simp [color,a,b,same]

private theorem mixed_of_same_color {f : CNF Nat} {s t : Site} (hs : s ∈ sites f) (ht : t ∈ sites f)
    (different : s ≠ t) (eq : color (sites f) s = color (sites f) t) :
    (sites f).any (opposite s) = true ∧ s.2.1 = t.2.1 := by
  cases a : (sites f).any (opposite s) <;> cases b : (sites f).any (opposite t)
  · simp [color,a,b] at eq
    exact (different (sites_first_injective hs ht eq)).elim
  · simp [color,a,b] at eq
  · simp [color,a,b] at eq
  · simpa [color,a,b] using eq

private theorem same_sign_of_exception {f : CNF Nat} {s t : Site}
    (hs : s ∈ sites f) (ht : t ∈ sites f) (name : s.2.1 = t.2.1)
    (allowed : ¬ Adjacent (encode f).2 s.1 t.1) : s.2.2 = t.2.2 := by
  by_contra sign
  exact allowed ((adjacent_iff hs ht).mpr (opposite_iff.mpr ⟨name,sign⟩))

private theorem no_four {f : CNF Nat} {name : Nat} (cap : f.vars.count name ≤ 3)
    {s t u z : Site} (hs : s ∈ sameName f name) (ht : t ∈ sameName f name)
    (hu : u ∈ sameName f name) (hz : z ∈ sameName f name) (distinct : [s,t,u,z].Nodup) : False := by
  have cover : [s,t,u,z] ⊆ sameName f name := by
    intro a used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> assumption
  have count := distinct.length_le_of_subset cover
  simp only [List.length_cons,List.length_nil,sameName_length] at count
  omega

private theorem same_name_site {f : CNF Nat} {name : Nat} {s : Site}
    (seen : s ∈ sites f) (eq : s.2.1 = name) : s ∈ sameName f name :=
  List.mem_filter.mpr ⟨seen,beq_iff_eq.mpr eq⟩

theorem exception_has_three_occurrences {f : CNF Nat} {c : Color} {v w : Vertex}
    (pair : Exception (labeled f) c v w) :
    ∃ l, actual f v = some l ∧ 3 ≤ f.vars.count l.1 := by
  obtain ⟨s,hs,rfl,cs⟩ := labeled_iff.mp pair.2.1
  obtain ⟨t,ht,rfl,ct⟩ := labeled_iff.mp pair.2.2.1
  have st : s ≠ t := fun eq => pair.1 (congrArg Prod.fst eq)
  obtain ⟨mixed,same⟩ := mixed_of_same_color hs ht st (cs.trans ct.symm)
  have sign := same_sign_of_exception hs ht same pair.2.2.2
  obtain ⟨p,hp,oppositeP⟩ := List.any_eq_true.mp mixed
  obtain ⟨pName,pSign⟩ := opposite_iff.mp oppositeP
  have sp : s ≠ p := fun eq => pSign (congrArg (fun x : Site => x.2.2) eq)
  have tp : t ≠ p := fun eq => pSign (sign.trans (congrArg (fun x : Site => x.2.2) eq))
  have cover : [s,t,p] ⊆ sameName f s.2.1 := by
    intro a used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact same_name_site hs rfl
    · exact same_name_site ht same.symm
    · exact same_name_site hp pName.symm
  have distinct : [s,t,p].Nodup := by simp [st,sp,tp]
  exact ⟨s.2,site_iff.mp hs,by simpa only [List.length_cons,List.length_nil,sameName_length]
    using distinct.length_le_of_subset cover⟩

private theorem one_exception_labeled {f : CNF Nat} (cap : ∀ v, f.vars.count v ≤ 3)
    {c : Color} {v w x y : Vertex} (a : Exception (labeled f) c v w)
    (b : Exception (labeled f) c x y) : (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
  obtain ⟨s,hs,rfl,cs⟩ := labeled_iff.mp a.2.1
  obtain ⟨t,ht,rfl,ct⟩ := labeled_iff.mp a.2.2.1
  obtain ⟨u,hu,rfl,cu⟩ := labeled_iff.mp b.2.1
  obtain ⟨z,hz,rfl,cz⟩ := labeled_iff.mp b.2.2.1
  have st : s ≠ t := fun h => a.1 (congrArg Prod.fst h)
  have uz : u ≠ z := fun h => b.1 (congrArg Prod.fst h)
  obtain ⟨mixed,nt⟩ := mixed_of_same_color hs ht st (cs.trans ct.symm)
  have name {q : Site} (seen : q ∈ sites f) (cq : color (sites f) q = c) : q.2.1 = s.2.1 := by
    by_cases eq : s = q
    · rw [eq]
    · exact (mixed_of_same_color hs seen eq (cs.trans cq.symm)).2.symm
  have nu := name hu cu
  have nz := name hz cz
  have signT := same_sign_of_exception hs ht nt a.2.2.2
  have signZ := same_sign_of_exception hu hz (nu.trans nz.symm) b.2.2.2
  have nsites := cap s.2.1
  have inS := same_name_site hs (rfl : s.2.1 = s.2.1)
  have inT := same_name_site ht nt.symm
  have inU := same_name_site hu nu
  have inZ := same_name_site hz nz
  have site_ne_of_sign {p q : Site} (h : p.2.2 ≠ q.2.2) : p ≠ q :=
    fun eq => h (congrArg (fun a : Site => a.2.2) eq)
  by_cases sign : s.2.2 = u.2.2
  · obtain ⟨p,hp,test⟩ := List.any_eq_true.mp mixed
    obtain ⟨np,signP⟩ := opposite_iff.mp test
    have inP := same_name_site hp np.symm
    have bounded_pair {q : Site} (inQ : q ∈ sameName f s.2.1) (signQ : s.2.2 = q.2.2) :
        q = s ∨ q = t := by
      by_contra! different
      exact no_four nsites inS inT inQ inP (by
        simp [st,Ne.symm different.1,Ne.symm different.2,site_ne_of_sign signP,
          site_ne_of_sign (signT.symm.trans_ne signP),site_ne_of_sign (signQ.symm.trans_ne signP)])
    rcases bounded_pair inU sign with rfl | rfl <;>
      rcases bounded_pair inZ (sign.trans signZ) with rfl | rfl
    · exact (uz rfl).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (uz rfl).elim
  · exfalso
    have signSZ : s.2.2 ≠ z.2.2 := fun equal => sign (equal.trans signZ.symm)
    exact no_four nsites inS inT inU inZ (by
      simp [st,uz,site_ne_of_sign sign,site_ne_of_sign signSZ,
        site_ne_of_sign (signT.symm.trans_ne sign),site_ne_of_sign (signT.symm.trans_ne signSZ)])

theorem labeled_shape (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3)
    (cap : ∀ v, f.vars.count v ≤ 3) : Shape (labeled f) := by
  refine ⟨encode_bounded f width cap,?_,?_,?_,one_exception_labeled cap⟩
  · intro v
    constructor
    · intro used
      obtain ⟨s,hs,eq⟩ := blocks_has_site used
      exact ⟨color (sites f) s,labeled_iff.mpr ⟨s,hs,eq,rfl⟩⟩
    · rintro ⟨c,used⟩
      obtain ⟨⟨w,l⟩,seen,rfl,_⟩ := labeled_iff.mp used
      exact site_in_blocks seen
  · intro v c d hc hd
    obtain ⟨s,hs,eq,cs⟩ := labeled_iff.mp hc
    obtain ⟨t,ht,et,ct⟩ := labeled_iff.mp hd
    rw [← cs,← ct,sites_first_injective hs ht (eq.trans et.symm)]
  · intro v w c d hc hd edge
    obtain ⟨s,hs,rfl,rfl⟩ := labeled_iff.mp hc
    obtain ⟨t,ht,rfl,rfl⟩ := labeled_iff.mp hd
    exact color_of_adjacent hs ht edge

def reduce (f : CNF Nat) : Input := labeled (checkedSource f)

theorem reduce_shape (f : CNF Nat) : Shape (reduce f) :=
  labeled_shape _ (fun r used => ((checkedSource_limits f).1 r used).2) (checkedSource_limits f).2

theorem reduce_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ HasTransversal (reduce f).1 :=
  (checkedSource_exact f).trans (encode_exact (checkedSource f)).symm

end CanonicalResidual.ConflictTransversal.ClassRelaxation
