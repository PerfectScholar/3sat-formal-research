import ResidualPhaseChoiceHellyProductDistinctEntry

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice Domain offer options allowed others support joint)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)

def aliasValue (w : Lit) (i : Nat) : Lit := (aliasOffer (0,w) i).2

def mainAnchors : Triple := (aliasOffer anchors.1 0,aliasOffer anchors.2.1 0,aliasOffer anchors.2.2 0)

def mainPrivate : Witnesses := (aliasValue privateTriple.1 0,aliasValue privateTriple.2.1 0,aliasValue privateTriple.2.2 0)

def initialData (f : CNF Nat) : Data :=
  let s := initial f
  let r := aliasDomain (pivot f)
  let after := ChoiceHelly.project s r
  ((s.2,r),after.2,options after.1)

def initialQuery (f : CNF Nat) : Data := narrow (trim (initialData f)) mainAnchors mainPrivate

set_option maxHeartbeats 820000
set_option maxRecDepth 5000
attribute [local irreducible] initial

private theorem old_link {f : CNF Nat} {pool : List Choice} {a b : Choice} :
    (a,b) ∈ links f pool ↔ a ∈ pool ∧ b ∈ pool ∧ admitsEdge f (a,b) = true := by
  constructor
  · intro seen
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp seen
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp rest
    cases eq
    exact ⟨hx,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩
  · rintro ⟨ha,hb,pass⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,pass⟩)⟩

private theorem allowed_alias {f : CNF Nat} {a b : Choice} (ha : a ∈ options (rows f)) (hb : b ∈ options (rows f))
    (apart : a.1 ≠ b.1) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    allowed (initial f).2 (aliasOffer a i) (aliasOffer b j) = allowed (state f).2 a b := by
  have same := Entry.rejects_symm f a b
  have symmetry : admitsEdge f (a,b) = admitsEdge f (b,a) := by
    simp only [Entry.rejects,bne_iff_ne.mpr apart,bne_iff_ne.mpr (Ne.symm apart),Bool.true_and] at same
    exact Bool.not_inj same
  apply Bool.eq_iff_iff.mpr
  rw [allowed_initial ha hb hi hj]
  change Entry.rejects f a b = false ↔ allowed (links f (options (rows f))) a b = true
  simp [Entry.rejects,bne_iff_ne.mpr apart,allowed,old_link,ha,hb,← symmetry]

private theorem rest_alias (f : CNF Nat) : others (initial f).1 (aliasDomain (pivot f)) =
    (others (rows f) (pivot f)).map aliasDomain := by
  rw [initial_rows]
  simp only [others,List.filter_map]
  rfl

private theorem rest_pos {f : CNF Nat} {a : Choice} (h : a ∈ options (others (rows f) (pivot f))) : a.1 ≠ 0 := by
  obtain ⟨r,hr,rest⟩ := List.mem_flatMap.mp h
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp rest
  exact bne_iff_ne.mp (List.mem_filter.mp hr).2

private theorem rest_all {f : CNF Nat} {a : Choice} (h : a ∈ options (others (rows f) (pivot f))) : a ∈ options (rows f) := by
  obtain ⟨r,hr,rest⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp hr).1,rest⟩

private theorem pivot_alias {f : CNF Nat} {w : Lit} : w ∈ (aliasDomain (pivot f)).1 ↔
    ∃ v ∈ (pivot f).1, ∃ i < 3, aliasValue v i = w := mem_alias_domain

private theorem support_alias {f : CNF Nat} {w : Lit} (hw : w ∈ (pivot f).1)
    {a : Choice} (ha : a ∈ options (others (rows f) (pivot f))) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    supports (initialData f).1 (aliasValue w i) (aliasOffer a j) = supports (data f).1 w a :=
  allowed_alias (ChoicePair.offer_mem List.mem_cons_self hw) (rest_all ha) (Ne.symm (rest_pos ha)) hi hj

private theorem some_support_alias {f : CNF Nat} {a : Choice} (ha : a ∈ options (others (rows f) (pivot f)))
    {j : Nat} (hj : j < 3) : support (initial f).2 (aliasDomain (pivot f)) (aliasOffer a j) = true ↔
     support (state f).2 (pivot f) a = true := by
  constructor
  · intro pass
    obtain ⟨w,hw,good⟩ := List.any_eq_true.mp pass
    obtain ⟨v,hv,i,hi,rfl⟩ := pivot_alias.mp hw
    exact List.any_eq_true.mpr ⟨v,hv,(support_alias hv ha hi hj).symm.trans good⟩
  · intro pass
    obtain ⟨v,hv,good⟩ := List.any_eq_true.mp pass
    exact List.any_eq_true.mpr ⟨aliasValue v 0,pivot_alias.mpr ⟨v,hv,0,by decide,rfl⟩,
      (support_alias hv ha (by decide) hj).trans good⟩

theorem projected_pool_alias {f : CNF Nat} {x : Choice} : x ∈ (initialData f).2.2 ↔
    ∃ a ∈ (data f).2.2, ∃ j < 3, aliasOffer a j = x := by
  unfold initialData
  simp only [Local.projected_option,rest_alias]
  constructor
  · rintro ⟨outer,seen⟩
    obtain ⟨a,ha,j,hj,rfl⟩ := mem_alias_options.mp outer
    exact ⟨a,Local.projected_option.mpr ⟨ha,(some_support_alias ha hj).mp seen⟩,j,hj,rfl⟩
  · rintro ⟨a,ha,j,hj,rfl⟩
    obtain ⟨old,live⟩ := Local.projected_option.mp ha
    exact ⟨mem_alias_options.mpr ⟨a,old,j,hj,rfl⟩,(some_support_alias old hj).mpr live⟩

private theorem joint_alias {f : CNF Nat} {a b : Choice}
    (ha : a ∈ options (others (rows f) (pivot f))) (hb : b ∈ options (others (rows f) (pivot f)))
    {i j : Nat} (hi : i < 3) (hj : j < 3) :
    joint (initial f).2 (aliasDomain (pivot f)) (aliasOffer a i) (aliasOffer b j) = true ↔
      joint (state f).2 (pivot f) a b = true := by
  constructor
  · intro z
    obtain ⟨w,hw,seen⟩ := List.any_eq_true.mp z
    obtain ⟨v,hv,k,hk,rfl⟩ := pivot_alias.mp hw
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp seen
    exact List.any_eq_true.mpr ⟨v,hv,Bool.and_eq_true_iff.mpr
      ⟨(support_alias hv ha hk hi).symm.trans one,(support_alias hv hb hk hj).symm.trans two⟩⟩
  · intro z
    obtain ⟨v,hv,seen⟩ := List.any_eq_true.mp z
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp seen
    exact List.any_eq_true.mpr ⟨aliasValue v 0,pivot_alias.mpr ⟨v,hv,0,by decide,rfl⟩,
      Bool.and_eq_true_iff.mpr ⟨(support_alias hv ha (by decide) hi).trans one,(support_alias hv hb (by decide) hj).trans two⟩⟩

private theorem coherent_alias_cross {f : CNF Nat} {a b : Choice} (ha : a ∈ (data f).2.2) (hb : b ∈ (data f).2.2)
    (apart : a.1 ≠ b.1) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    coherent (initialData f).2.1 (aliasOffer a i) (aliasOffer b j) = coherent (data f).2.1 a b := by
  have ax := (Local.projected_option.mp ha).1
  have bx := (Local.projected_option.mp hb).1
  have diff : ((aliasOffer a i).1 == (aliasOffer b j).1) = false := beq_eq_false_iff_ne.mpr apart
  apply Bool.eq_iff_iff.mpr
  simp only [coherent,diff,beq_eq_false_iff_ne.mpr apart,Bool.false_eq_true,ite_false]
  change allowed (constrain (initial f).2 (aliasDomain (pivot f))) (aliasOffer a i) (aliasOffer b j) = true ↔
    allowed (constrain (state f).2 (pivot f)) a b = true
  rw [allowed_constrain,allowed_constrain,allowed_alias (rest_all ax) (rest_all bx) apart hi hj,joint_alias ax bx hi hj]

/-- A saturated expansion replaces each original choice and witness by three
aliases. Only compatibility across different rows needs to be transported. -/
structure Expansion (src dst : Data) : Prop where
  menu : ∀ w, w ∈ dst.1.2.1 ↔ ∃ v ∈ src.1.2.1, ∃ i < 3, aliasValue v i = w
  pool : ∀ x, x ∈ dst.2.2 ↔ ∃ a ∈ src.2.2, ∃ i < 3, aliasOffer a i = x
  cross : ∀ a ∈ src.2.2, ∀ b ∈ src.2.2, a.1 ≠ b.1 → ∀ i < 3, ∀ j < 3,
    coherent dst.2.1 (aliasOffer a i) (aliasOffer b j) = coherent src.2.1 a b
  permits : ∀ w ∈ src.1.2.1, ∀ a ∈ src.2.2, ∀ i < 3, ∀ j < 3,
    supports dst.1 (aliasValue w i) (aliasOffer a j) = supports src.1 w a

theorem initial_expansion (f : CNF Nat) : Expansion (data f) (initialData f) :=
  ⟨fun _ => pivot_alias,fun _ => projected_pool_alias,fun _ ha _ hb apart _ hi _ hj => coherent_alias_cross ha hb apart hi hj,
    fun _ hw _ ha _ hi _ hj => support_alias hw (Local.projected_option.mp ha).1 hi hj⟩

private theorem Expansion.project_pair {src dst : Data} (h : Expansion src dst)
    {a b : Choice} (ha : a ∈ src.2.2) (hb : b ∈ src.2.2) {i j : Nat} (hi : i < 3) (hj : j < 3)
    (good : coherent dst.2.1 (aliasOffer a i) (aliasOffer b j) = true) : coherent src.2.1 a b = true := by
  by_cases same : a.1 = b.1
  · have attr : (aliasOffer a i).2 = (aliasOffer b j).2 := by
      simpa only [coherent,show (aliasOffer a i).1 = (aliasOffer b j).1 from same,
        beq_self_eq_true,ite_true,beq_iff_eq] using good
    obtain ⟨rfl,_⟩ := alias_inj hi hj (Prod.ext same attr)
    simp [coherent]
  · exact (h.cross a ha b hb same i hi j hj).symm.trans good

private theorem Expansion.lift_pair {src dst : Data} (h : Expansion src dst)
    {a b : Choice} (ha : a ∈ src.2.2) (hb : b ∈ src.2.2)
    (good : coherent src.2.1 a b = true) : coherent dst.2.1 (aliasOffer a 0) (aliasOffer b 0) = true := by
  by_cases same : a.1 = b.1
  · have lit : a.2 = b.2 := by simpa [coherent,same] using good
    have eq := Prod.ext same lit
    subst b
    simp [coherent]
  · exact (h.cross a ha b hb same 0 (by decide) 0 (by decide)).trans good

theorem Expansion.trim {src dst : Data} (h : Expansion src dst) : Expansion (trim src) (trim dst) := by
  have keep {a : Choice} (ha : a ∈ src.2.2) {j : Nat} (hj : j < 3) :
      constraining dst (aliasOffer a j) = true ↔ constraining src a = true := by
    constructor
    · intro pass
      obtain ⟨p,hp,witness⟩ := List.any_eq_true.mp pass
      obtain ⟨w,hw,i,hi,rfl⟩ := (h.menu p).mp hp
      exact List.any_eq_true.mpr ⟨w,hw,by simpa only [h.permits w hw a ha i hi j hj] using witness⟩
    · intro pass
      obtain ⟨w,hw,witness⟩ := List.any_eq_true.mp pass
      exact List.any_eq_true.mpr ⟨aliasValue w 0,(h.menu _).mpr ⟨w,hw,0,by decide,rfl⟩,
        by simpa only [h.permits w hw a ha 0 (by decide) j hj] using witness⟩
  refine ⟨h.menu,?_,?_,?_⟩
  · intro x
    simp only [Critical.trim,Critical.anchors,List.mem_filter]
    constructor
    · rintro ⟨found,hits⟩
      obtain ⟨a,ha,i,hi,rfl⟩ := (h.pool x).mp found
      exact ⟨a,⟨ha,(keep ha hi).mp hits⟩,i,hi,rfl⟩
    · rintro ⟨a,⟨ha,live⟩,i,hi,rfl⟩
      exact ⟨(h.pool _).mpr ⟨a,ha,i,hi,rfl⟩,(keep ha hi).mpr live⟩
  · intro a ha b hb
    exact h.cross a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
  · intro w hw a ha
    exact h.permits w hw a (List.mem_filter.mp ha).1

private theorem anchor_ids {f : CNF Nat} {a : Choice} (live : a ∈ (localQuery f).2.2) : 4 ≤ a.1 := by
  obtain ⟨k,_,eq⟩ := variable_offer_iff.mp (query_pool.mp live).1
  omega

theorem query_expansion (f : CNF Nat) : Expansion (localQuery f) (initialQuery f) := by
  let src := trim (data f)
  let dst := trim (initialData f)
  have h : Expansion src dst := (initial_expansion f).trim
  obtain ⟨ta,tb,tc⟩ := anchors_in_trim f
  have za : privateTriple.1 ∈ src.1.2.1 := by simp [src,trim,data,pivot,privateVals,privateTriple]
  have zb : privateTriple.2.1 ∈ src.1.2.1 := by simp [src,trim,data,pivot,privateVals,privateTriple]
  have zc : privateTriple.2.2 ∈ src.1.2.1 := by simp [src,trim,data,pivot,privateVals,privateTriple]
  have menuLit (w : Lit) (hw : w ∈ src.1.2.1) (i : Nat) (hi : i < 3) :
      fitsTriple dst.1 (aliasValue w i) mainAnchors = fitsTriple src.1 w anchors := by
    simp only [fitsTriple,mainAnchors,h.permits w hw _ ta i hi 0 (by decide),h.permits w hw _ tb i hi 0 (by decide),
      h.permits w hw _ tc i hi 0 (by decide)]
  have meet (a : Choice) (ha : a ∈ src.2.2) (j : Nat) (hj : j < 3) :
      meets dst.1 mainPrivate (aliasOffer a j) = meets src.1 privateTriple a := by
    simp only [meets,mainPrivate,h.permits _ za a ha 0 (by decide) j hj,h.permits _ zb a ha 0 (by decide) j hj,
      h.permits _ zc a ha 0 (by decide) j hj]
  refine ⟨?_,?_,?_,?_⟩
  · intro w
    change w ∈ dst.1.2.1.filter (fun v => fitsTriple dst.1 v mainAnchors) ↔
      ∃ v ∈ src.1.2.1.filter (fun v => fitsTriple src.1 v anchors), ∃ i < 3, aliasValue v i = w
    simp only [List.mem_filter]
    constructor
    · rintro ⟨hw,inside⟩
      obtain ⟨v,hv,i,hi,rfl⟩ := (h.menu w).mp hw
      exact ⟨v,⟨hv,(menuLit v hv i hi).symm.trans inside⟩,i,hi,rfl⟩
    · rintro ⟨v,⟨hv,inside⟩,i,hi,rfl⟩
      exact ⟨(h.menu _).mpr ⟨v,hv,i,hi,rfl⟩,(menuLit v hv i hi).trans inside⟩
  · intro x
    change x ∈ dst.2.2.filter (keepTail dst mainAnchors mainPrivate) ↔
      ∃ a ∈ src.2.2.filter (keepTail src anchors privateTriple), ∃ j < 3, aliasOffer a j = x
    simp only [List.mem_filter]
    constructor
    · rintro ⟨hx,keep⟩
      obtain ⟨a,ha,j,hj,rfl⟩ := (h.pool x).mp hx
      have bits := Bool.and_eq_true_iff.mp keep
      have selected : (coherent dst.2.1 mainAnchors.1 (aliasOffer a j) &&
        coherent dst.2.1 mainAnchors.2.1 (aliasOffer a j) && coherent dst.2.1 mainAnchors.2.2 (aliasOffer a j)) = true := bits.1
      obtain ⟨both,cb⟩ := Bool.and_eq_true_iff.mp selected
      obtain ⟨ab,bb⟩ := Bool.and_eq_true_iff.mp both
      have old : Anchored.around src.2.1 anchors a = true := by
        exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨h.project_pair ta ha (by decide) hj ab,h.project_pair tb ha (by decide) hj bb⟩,
          h.project_pair tc ha (by decide) hj cb⟩
      exact ⟨a,⟨ha,Bool.and_eq_true_iff.mpr ⟨old,(meet a ha j hj).symm.trans bits.2⟩⟩,j,hj,rfl⟩
    · rintro ⟨a,⟨ha,keep⟩,j,hj,rfl⟩
      have hv : a ∈ (localQuery f).2.2 := List.mem_filter.mpr ⟨ha,keep⟩
      have pos := anchor_ids hv
      have ca : anchors.1.1 ≠ a.1 := by change 1 ≠ a.1; omega
      have cb : anchors.2.1.1 ≠ a.1 := by change 2 ≠ a.1; omega
      have cc : anchors.2.2.1 ≠ a.1 := by change 3 ≠ a.1; omega
      refine ⟨(h.pool _).mpr ⟨a,ha,j,hj,rfl⟩,?_⟩
      simpa only [keepTail,Anchored.around,mainAnchors,h.cross _ ta a ha ca 0 (by decide) j hj,
        h.cross _ tb a ha cb 0 (by decide) j hj,h.cross _ tc a ha cc 0 (by decide) j hj,meet a ha j hj] using keep
  · intro a ha b hb
    exact h.cross a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
  · intro w hw a ha
    exact h.permits w (List.mem_filter.mp hw).1 a (List.mem_filter.mp ha).1

theorem initial_event (f : CNF Nat) :
    let d := trim (initialData f)
    mainAnchors.1 ∈ d.2.2 ∧ mainAnchors.2.1 ∈ d.2.2 ∧ mainAnchors.2.2 ∈ d.2.2 ∧
      Anchored.linked d.2.1 mainAnchors = true ∧ privateWitnesses d.1 mainAnchors mainPrivate = true := by
  have h := (initial_expansion f).trim
  obtain ⟨a,b,c⟩ := anchors_in_trim f
  have ab : anchors.1.1 ≠ anchors.2.1.1 := by decide
  have ac : anchors.1.1 ≠ anchors.2.2.1 := by decide
  have bc : anchors.2.1.1 ≠ anchors.2.2.1 := by decide
  have edge {x y : Choice} (hx : x ∈ (trim (data f)).2.2) (hy : y ∈ (trim (data f)).2.2) (diff : x.1 ≠ y.1) :
      Anchored.distinctLink (trim (initialData f)).2.1 (aliasOffer x 0) (aliasOffer y 0) =
      Anchored.distinctLink (trim (data f)).2.1 x y := by
    have same := h.cross x hx y hy diff 0 (by decide) 0 (by decide)
    have beq : (x.1 == y.1) = false := beq_eq_false_iff_ne.mpr diff
    have ne : (x.1 != y.1) = true := bne_iff_ne.mpr diff
    simpa only [Anchored.distinctLink,coherent,aliasOffer,beq,ne,Bool.false_eq_true,ite_false,Bool.true_and] using same
  have ha : privateTriple.1 ∈ (trim (data f)).1.2.1 := by simp [trim,data,pivot,privateVals,privateTriple]
  have hb : privateTriple.2.1 ∈ (trim (data f)).1.2.1 := by simp [trim,data,pivot,privateVals,privateTriple]
  have hc : privateTriple.2.2 ∈ (trim (data f)).1.2.1 := by simp [trim,data,pivot,privateVals,privateTriple]
  refine ⟨(h.pool _).mpr ⟨_,a,0,by decide,rfl⟩,(h.pool _).mpr ⟨_,b,0,by decide,rfl⟩,
    (h.pool _).mpr ⟨_,c,0,by decide,rfl⟩,?_,?_⟩
  · simpa only [Anchored.linked,mainAnchors,edge a b ab,edge a c ac,edge b c bc] using anchors_linked f
  · simpa only [privateWitnesses,excludes,mainAnchors,mainPrivate,h.permits _ ha _ a 0 (by decide) 0 (by decide),
      h.permits _ ha _ b 0 (by decide) 0 (by decide),h.permits _ ha _ c 0 (by decide) 0 (by decide),
      h.permits _ hb _ a 0 (by decide) 0 (by decide),h.permits _ hb _ b 0 (by decide) 0 (by decide),
      h.permits _ hb _ c 0 (by decide) 0 (by decide),h.permits _ hc _ a 0 (by decide) 0 (by decide),
      h.permits _ hc _ b 0 (by decide) 0 (by decide),h.permits _ hc _ c 0 (by decide) 0 (by decide)] using anchors_private f

theorem logical_cross {f : CNF Nat} {a b : Choice} (ha : a ∈ (localQuery f).2.2) (hb : b ∈ (localQuery f).2.2)
    (apart : a.1 ≠ b.1) : coherent (localQuery f).2.1 a b = true := by
  have ax : a ∈ (data f).2.2 := (List.mem_filter.mp (List.mem_filter.mp ha).1).1
  have bx : b ∈ (data f).2.2 := (List.mem_filter.mp (List.mem_filter.mp hb).1).1
  have aRest := (Local.projected_option.mp ax).1
  have bRest := (Local.projected_option.mp bx).1
  have adm {x y : Choice} (hx : x.1 ≠ 0) (hy : y.1 ≠ 0) (diff : x.1 ≠ y.1) : admitsEdge f (x,y) = true := by
    simp [admitsEdge,hx,hy,bne_iff_ne.mpr diff]
  have both : allowed (state f).2 a b = true := by
    change allowed (links f (options (rows f))) a b = true
    simp [allowed,old_link,rest_all aRest,rest_all bRest,adm (rest_pos aRest) (rest_pos bRest) apart,
      adm (rest_pos bRest) (rest_pos aRest) (Ne.symm apart)]
  have w : (0,false) ∈ (pivot f).1 := by simp [pivot,privateVals]
  have one {x : Choice} (hx : x ∈ (data f).2.2) (pos : 4 ≤ x.1) :
      supports (data f).1 (0,false) x = true := by
    rw [supports_exact w (projected_pool.mp hx)]
    simp [fits,Nat.not_lt.mpr pos]
  have witness : joint (state f).2 (pivot f) a b = true := List.any_eq_true.mpr
    ⟨(0,false),w,Bool.and_eq_true_iff.mpr ⟨one ax (anchor_ids ha),one bx (anchor_ids hb)⟩⟩
  have out : allowed (constrain (state f).2 (pivot f)) a b = true := (allowed_constrain ..).mpr ⟨both,witness⟩
  change coherent (constrain (state f).2 (pivot f)) a b = true
  simpa [coherent,apart] using out

theorem physical_cross {f : CNF Nat} {x y : Choice} (hx : x ∈ (initialQuery f).2.2) (hy : y ∈ (initialQuery f).2.2)
    (apart : x.1 ≠ y.1) : coherent (initialQuery f).2.1 x y = true := by
  have h := query_expansion f
  obtain ⟨a,ha,i,hi,rfl⟩ := (h.pool x).mp hx
  obtain ⟨b,hb,j,hj,rfl⟩ := (h.pool y).mp hy
  exact (h.cross a ha b hb apart i hi j hj).trans (logical_cross ha hb apart)

theorem Expansion.all_coherent {src dst : Data} (h : Expansion src dst) : AllCoherent dst ↔ AllCoherent src := by
  constructor
  · intro all q live fit
    let pick : Choice → Choice := fun a => aliasOffer a 0
    have actual {x : Choice} (hx : x ∈ q.map pick) : x ∈ dst.2.2 := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (h.pool _).mpr ⟨a,live a ha,0,by decide,rfl⟩
    have together {x y : Choice} (hx : x ∈ q.map pick) (hy : y ∈ q.map pick) : coherent dst.2.1 x y = true := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      exact h.lift_pair (live a ha) (live b hb) (fit a ha b hb)
    obtain ⟨w,hw,works⟩ := all (q.map pick) (fun _ => actual) (fun _ hx _ hy => together hx hy)
    obtain ⟨v,hv,i,hi,rfl⟩ := (h.menu w).mp hw
    exact ⟨v,hv,fun a ha => (h.permits v hv a (live a ha) i hi 0 (by decide)).symm.trans
      (works (pick a) (List.mem_map_of_mem ha))⟩
  · intro all q live fit
    let old := src.2.2.filter (fun a => offsets.any (fun i => q.contains (aliasOffer a i)))
    have get (a : Choice) (ha : a ∈ old) : a ∈ src.2.2 ∧ ∃ i < 3, aliasOffer a i ∈ q := by
      have facts := List.mem_filter.mp ha
      obtain ⟨i,hi,works⟩ := List.any_eq_true.mp facts.2
      exact ⟨facts.1,i,(offset_iff i).mp hi,List.contains_iff_mem.mp works⟩
    have together (a : Choice) (ha : a ∈ old) (b : Choice) (hb : b ∈ old) : coherent src.2.1 a b = true := by
      obtain ⟨ax,i,hi,x⟩ := get a ha
      obtain ⟨bx,j,hj,y⟩ := get b hb
      exact h.project_pair ax bx hi hj (fit _ x _ y)
    obtain ⟨w,hw,works⟩ := all old (fun a ha => (get a ha).1) together
    refine ⟨aliasValue w 0,(h.menu _).mpr ⟨w,hw,0,by decide,rfl⟩,fun x hx => ?_⟩
    obtain ⟨a,ha,j,hj,rfl⟩ := (h.pool x).mp (live x hx)
    have oldLive : a ∈ old := List.mem_filter.mpr ⟨ha,List.any_eq_true.mpr
      ⟨j,(offset_iff j).mpr hj,List.contains_iff_mem.mpr hx⟩⟩
    exact (h.permits w hw a ha 0 (by decide) j hj).trans (works a oldLive)

theorem initial_query_exact (f : CNF Nat) : ¬ AllCoherent (initialQuery f) ↔ f.Satisfiable :=
  (not_congr (query_expansion f).all_coherent).trans (uncovered_iff_satisfiable f)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry
