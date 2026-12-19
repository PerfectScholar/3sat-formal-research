import ResidualColourPaletteBoundaryGateWitnessSparseEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple

open Cslib.Logic.PL
open WitnessPath (Edges Supported)
open WitnessSparse (Graph Regular)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

abbrev ChoiceRow := Clause Nat
abbrev Slots := Literal Nat × Literal Nat × Literal Nat
abbrev Mask := Bool × Bool × Bool
abbrev Candidate := Literal Nat × CNF Nat
abbrev Record := Mask × Candidate
abbrev Query := Edges × Slots × CNF Nat
abbrev Triple := Candidate × Candidate × Candidate
abbrev Pools := List Candidate × List Candidate × List Candidate

def slots (r : ChoiceRow) : Slots :=
  let a := r.headD (0,false)
  (a,r.tail.headD a,r.tail.tail.headD a)

def mask (q : Edges × Slots) (p : Literal Nat) : Mask :=
  (q.1.contains (p,q.2.1),q.1.contains (p,q.2.2.1),q.1.contains (p,q.2.2.2))

def missingA : Mask := (false,true,true)
def missingB : Mask := (true,false,true)
def missingC : Mask := (true,true,false)

def footprint (q : CNF Nat × Literal Nat) : CNF Nat :=
  ((q.1.dedup.filter fun r => r.contains q.2).take 3)

def records (q : Query) : List Record :=
  (WitnessBinary.alphabet q.2.2).map fun p => (mask (q.1,q.2.1) p,(p,footprint (q.2.2,p)))

def pool (q : List Record × Mask) : List Candidate :=
  (q.1.filter fun e => e.1 == q.2).map Prod.snd

def host (t : Triple) : Bool :=
  t.1.2.any fun a => t.2.1.2.any fun b => t.2.2.2.any fun c =>
    a != b && a != c && b != c

def coherent (q : Edges × Triple) : Bool :=
  q.1.contains (q.2.1.1,q.2.2.1.1) && q.1.contains (q.2.1.1,q.2.2.2.1) &&
    q.1.contains (q.2.2.1.1,q.2.2.2.1) && host q.2

def scan (q : Edges × Pools) : Bool :=
  q.2.1.any fun a => q.2.2.1.any fun b => q.2.2.2.any fun c => coherent (q.1,(a,b,c))

def obstruction (q : Query) : Bool :=
  let es := records q
  scan (q.1,(pool (es,missingA),pool (es,missingB),pool (es,missingC)))

theorem slots_spec {r : ChoiceRow} (live : r ≠ []) (width : r.length ≤ 3) :
    (slots r).1 ∈ r ∧ (slots r).2.1 ∈ r ∧ (slots r).2.2 ∈ r ∧
      ∀ p ∈ r,p = (slots r).1 ∨ p = (slots r).2.1 ∨ p = (slots r).2.2 := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
  · exact (live rfl).elim
  · simp [slots]
  · simp [slots]
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by
      simp only [List.length_cons] at width
      omega)
    subst tail
    simp [slots]

theorem footprint_length (q : CNF Nat × Literal Nat) : (footprint q).length ≤ 3 := by
  rw [footprint,List.length_take]
  exact Nat.min_le_left ..

theorem footprint_sound {rs : CNF Nat} {p : Literal Nat} {r : ChoiceRow}
    (used : r ∈ footprint (rs,p)) : r ∈ rs ∧ p ∈ r := by
  have fit := List.mem_filter.mp ((List.take_sublist 3 _).subset used)
  exact ⟨List.mem_dedup.mp fit.1,List.contains_iff_mem.mp fit.2⟩

theorem footprint_avoids {rs : CNF Nat} {p : Literal Nat} {excluded : CNF Nat}
    (size : excluded.length ≤ 2) (available : ∃ r ∈ rs,p ∈ r ∧ r ∉ excluded) :
    ∃ r ∈ footprint (rs,p),r ∉ excluded := by
  classical
  let all := rs.dedup.filter fun r => r.contains p
  obtain ⟨r,hr,hp,away⟩ := available
  have inAll : r ∈ all := List.mem_filter.mpr ⟨List.mem_dedup.mpr hr,List.contains_iff_mem.mpr hp⟩
  change ∃ r ∈ all.take 3,r ∉ excluded
  by_cases small : all.length ≤ 3
  · exact ⟨r,by rwa [List.take_of_length_le small],away⟩
  · by_contra no
    push Not at no
    have fresh : all.Nodup := List.filter_sublist.nodup (List.nodup_dedup ..)
    have taken : (all.take 3).Nodup := (List.take_sublist ..).nodup fresh
    have length : (all.take 3).length = 3 := by rw [List.length_take,Nat.min_eq_left]; omega
    have subset : (all.take 3).toFinset ⊆ excluded.toFinset := fun r used =>
      List.mem_toFinset.mpr (no r (List.mem_toFinset.mp used))
    have smaller := Finset.card_le_card subset
    rw [List.toFinset_card_of_nodup taken,length] at smaller
    exact (by omega : ¬ 3 ≤ excluded.length) (smaller.trans (List.toFinset_card_le excluded))

theorem host_exact (t : Triple) : host t = true ↔
    ∃ a ∈ t.1.2,∃ b ∈ t.2.1.2,∃ c ∈ t.2.2.2,a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp only [host,List.any_eq_true,Bool.and_eq_true,bne_iff_ne]
  tauto

theorem compressed_host {rs : CNF Nat} {a b c : Literal Nat} {r s t : ChoiceRow}
    (rIn : r ∈ rs) (sIn : s ∈ rs) (tIn : t ∈ rs)
    (ra : a ∈ r) (sb : b ∈ s) (tc : c ∈ t) (rsNe : r ≠ s) (rtNe : r ≠ t) (stNe : s ≠ t) :
    host ((a,footprint (rs,a)),(b,footprint (rs,b)),(c,footprint (rs,c))) = true := by
  obtain ⟨r',hr',nr⟩ := footprint_avoids (excluded := [s,t]) le_rfl
    ⟨r,rIn,ra,by simp [rsNe,rtNe]⟩
  have rs' : r' ≠ s := fun e => nr (e.symm ▸ List.mem_cons_self)
  have rt' : r' ≠ t := fun e => nr (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s',hs',ns⟩ := footprint_avoids (excluded := [r',t]) le_rfl
    ⟨s,sIn,sb,by simp [rs'.symm,stNe]⟩
  have sr' : s' ≠ r' := fun e => ns (e.symm ▸ List.mem_cons_self)
  have st' : s' ≠ t := fun e => ns (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨t',ht',nt⟩ := footprint_avoids (excluded := [r',s']) le_rfl
    ⟨t,tIn,tc,by simp [rt'.symm,st'.symm]⟩
  have tr' : t' ≠ r' := fun e => nt (e.symm ▸ List.mem_cons_self)
  have ts' : t' ≠ s' := fun e => nt (e.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  exact (host_exact _).mpr ⟨r',hr',s',hs',t',ht',sr'.symm,tr'.symm,ts'.symm⟩

private theorem pool_exact {q : Query} {m : Mask} {z : Candidate} :
    z ∈ pool (records q,m) ↔ z.1 ∈ WitnessBinary.alphabet q.2.2 ∧
      z.2 = footprint (q.2.2,z.1) ∧ mask (q.1,q.2.1) z.1 = m := by
  constructor
  · intro found
    obtain ⟨e,he,eq⟩ := List.mem_map.mp found
    obtain ⟨eIn,tag⟩ := List.mem_filter.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp eIn
    subst z
    exact ⟨hp,rfl,beq_iff_eq.mp tag⟩
  · rintro ⟨used,foot,tag⟩
    exact List.mem_map.mpr ⟨(mask (q.1,q.2.1) z.1,(z.1,footprint (q.2.2,z.1))),
      List.mem_filter.mpr ⟨List.mem_map_of_mem used,beq_iff_eq.mpr tag⟩,Prod.ext rfl foot.symm⟩

def Triangle (q : Query) : Prop :=
  ∃ r ∈ q.2.2,∃ s ∈ q.2.2,∃ t ∈ q.2.2,r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
  ∃ a ∈ r,∃ b ∈ s,∃ c ∈ t,mask (q.1,q.2.1) a = missingA ∧
    mask (q.1,q.2.1) b = missingB ∧ mask (q.1,q.2.1) c = missingC ∧
    (a,b) ∈ q.1 ∧ (a,c) ∈ q.1 ∧ (b,c) ∈ q.1

theorem obstruction_exact (q : Query) : obstruction q = true ↔ Triangle q := by
  simp only [obstruction,scan,List.any_eq_true,coherent,Bool.and_eq_true,List.contains_iff_mem,and_assoc]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,ab,ac,bc,hasHost⟩
    obtain ⟨_,aFoot,aMask⟩ := pool_exact.mp ha
    obtain ⟨_,bFoot,bMask⟩ := pool_exact.mp hb
    obtain ⟨_,cFoot,cMask⟩ := pool_exact.mp hc
    obtain ⟨r,hr,s,hs,t,ht,rs,rt,st⟩ := (host_exact (a,b,c)).mp hasHost
    obtain ⟨rIn,ar⟩ := footprint_sound (aFoot ▸ hr)
    obtain ⟨sIn,bs⟩ := footprint_sound (bFoot ▸ hs)
    obtain ⟨tIn,ct⟩ := footprint_sound (cFoot ▸ ht)
    exact ⟨r,rIn,s,sIn,t,tIn,rs,rt,st,a.1,ar,b.1,bs,c.1,ct,aMask,bMask,cMask,ab,ac,bc⟩
  · rintro ⟨r,hr,s,hs,t,ht,rs,rt,st,a,ra,b,sb,c,tc,ma,mb,mc,ab,ac,bc⟩
    let a' : Candidate := (a,footprint (q.2.2,a))
    let b' : Candidate := (b,footprint (q.2.2,b))
    let c' : Candidate := (c,footprint (q.2.2,c))
    have take {p : Literal Nat} {u : ChoiceRow} (hu : u ∈ q.2.2) (hp : p ∈ u) :
        p ∈ WitnessBinary.alphabet q.2.2 :=
      WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨u,hu,hp⟩)
    exact ⟨a',pool_exact.mpr ⟨take hr ra,rfl,ma⟩,
      b',pool_exact.mpr ⟨take hs sb,rfl,mb⟩,c',pool_exact.mpr ⟨take ht tc,rfl,mc⟩,
      ab,ac,bc,compressed_host hr hs ht ra sb tc rs rt st⟩

theorem common_of_triangle_free {es : Edges} {r : ChoiceRow} {ns : CNF Nat} {a : ChoiceRow → Literal Nat}
    (live : r ≠ []) (width : r.length ≤ 3) (selected : ∀ t ∈ ns,a t ∈ t)
    (paired : ∀ u ∈ ns,∀ v ∈ ns,(a u,a v) ∈ es)
    (support : ∀ p q : Literal Nat,(p,q) ∈ es → ∃ l ∈ r,(p,l) ∈ es ∧ (q,l) ∈ es)
    (free : obstruction (es,slots r,ns) = false) :
    ∃ p ∈ r,∀ t ∈ ns,(a t,p) ∈ es := by
  classical
  obtain ⟨hA,hB,hC,all⟩ := slots_spec live width
  let f (u : ChoiceRow) := mask (es,slots r) (a u)
  have overlap {u v : ChoiceRow} (hu : u ∈ ns) (hv : v ∈ ns) :
      ((f u).1 = true ∧ (f v).1 = true) ∨
      ((f u).2.1 = true ∧ (f v).2.1 = true) ∨
      ((f u).2.2 = true ∧ (f v).2.2 = true) := by
    obtain ⟨l,hl,ul,vl⟩ := support (a u) (a v) (paired u hu v hv)
    rcases all l hl with rfl | rfl | rfl
    · exact Or.inl ⟨List.contains_iff_mem.mpr ul,List.contains_iff_mem.mpr vl⟩
    · exact Or.inr (Or.inl ⟨List.contains_iff_mem.mpr ul,List.contains_iff_mem.mpr vl⟩)
    · exact Or.inr (Or.inr ⟨List.contains_iff_mem.mpr ul,List.contains_iff_mem.mpr vl⟩)
  by_contra noCommon
  have excluded {p : Literal Nat} (used : p ∈ r) : ∃ t ∈ ns,(a t,p) ∉ es := by
    by_contra impossible
    push Not at impossible
    exact noCommon ⟨p,used,impossible⟩
  obtain ⟨u,hu,absentA⟩ := excluded hA
  obtain ⟨v,hv,absentB⟩ := excluded hB
  obtain ⟨w,hw,absentC⟩ := excluded hC
  have offA : (f u).1 = false := Bool.eq_false_iff.mpr (fun h => absentA (List.contains_iff_mem.mp h))
  have offB : (f v).2.1 = false := Bool.eq_false_iff.mpr (fun h => absentB (List.contains_iff_mem.mp h))
  have offC : (f w).2.2 = false := Bool.eq_false_iff.mpr (fun h => absentC (List.contains_iff_mem.mp h))
  have uv := overlap hu hv
  have uw := overlap hu hw
  have vw := overlap hv hw
  simp only [offA,offB,offC,Bool.false_eq_true,false_and,and_false,false_or,or_false] at uv uw vw
  have tagA : f u = missingA := Prod.ext offA (Prod.ext uw.1 uv.1)
  have tagB : f v = missingB := Prod.ext vw.1 (Prod.ext offB uv.2)
  have tagC : f w = missingC := Prod.ext vw.2 (Prod.ext uw.2 offC)
  have differentUV : u ≠ v := fun h =>
    (by decide : missingA ≠ missingB) (tagA.symm.trans ((congrArg f h).trans tagB))
  have differentUW : u ≠ w := fun h =>
    (by decide : missingA ≠ missingC) (tagA.symm.trans ((congrArg f h).trans tagC))
  have differentVW : v ≠ w := fun h =>
    (by decide : missingB ≠ missingC) (tagB.symm.trans ((congrArg f h).trans tagC))
  have found : Triangle (es,slots r,ns) :=
    ⟨u,hu,v,hv,w,hw,differentUV,differentUW,differentVW,a u,selected u hu,a v,selected v hv,a w,selected w hw,
      tagA,tagB,tagC,paired u hu v hv,paired u hu w hw,paired v hv w hw⟩
  exact Bool.noConfusion (free.symm.trans ((obstruction_exact _).mpr found))

def Common (es : Edges) (r : ChoiceRow) (p q t : Literal Nat) : Prop :=
  ∃ l ∈ r,(p,l) ∈ es ∧ (q,l) ∈ es ∧ (t,l) ∈ es

theorem complement_masks_separate {es : Edges} {r : ChoiceRow} {p q t : Literal Nat}
    (live : r ≠ []) (width : r.length ≤ 3)
    (first : mask (es,slots r) p = missingA) (second : mask (es,slots r) q = missingB)
    (third : mask (es,slots r) t = missingC) :
    (∃ l ∈ r,(p,l) ∈ es ∧ (q,l) ∈ es) ∧
    (∃ l ∈ r,(p,l) ∈ es ∧ (t,l) ∈ es) ∧
    (∃ l ∈ r,(q,l) ∈ es ∧ (t,l) ∈ es) ∧ ¬ Common es r p q t := by
  obtain ⟨a,b,c,all⟩ := slots_spec live width
  have left : (p,(slots r).2.2) ∈ es := List.contains_iff_mem.mp (congrArg (fun m : Mask => m.2.2) first)
  have mid : (q,(slots r).2.2) ∈ es := List.contains_iff_mem.mp (congrArg (fun m : Mask => m.2.2) second)
  have up : (p,(slots r).2.1) ∈ es := List.contains_iff_mem.mp (congrArg (fun m : Mask => m.2.1) first)
  have down : (t,(slots r).2.1) ∈ es := List.contains_iff_mem.mp (congrArg (fun m : Mask => m.2.1) third)
  have back : (q,(slots r).1) ∈ es := List.contains_iff_mem.mp (congrArg Prod.fst second)
  have front : (t,(slots r).1) ∈ es := List.contains_iff_mem.mp (congrArg Prod.fst third)
  refine ⟨⟨_,c,left,mid⟩,⟨_,b,up,down⟩,⟨_,a,back,front⟩,?_⟩
  rintro ⟨l,hl,hp,hq,ht⟩
  rcases all l hl with rfl | rfl | rfl
  · exact Bool.noConfusion ((congrArg Prod.fst first).symm.trans (List.contains_iff_mem.mpr hp))
  · exact Bool.noConfusion ((congrArg (fun m : Mask => m.2.1) second).symm.trans (List.contains_iff_mem.mpr hq))
  · exact Bool.noConfusion ((congrArg (fun m : Mask => m.2.2) third).symm.trans (List.contains_iff_mem.mpr ht))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple
