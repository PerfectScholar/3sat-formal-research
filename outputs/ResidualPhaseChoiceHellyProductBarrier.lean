import ResidualPhaseChoiceHellyProductControls
import ResidualBinaryFrameSelectorHardness

/-! Clause-falsifying rectangles are realized at a critical anchor event of
the actual pair projection. The exterior graph has at most two choices per part. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice Domain Relation State offer options allowed support joint others)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact)

def sites (f : CNF Nat) : List (Nat × Nat) := f.vars.dedup.zipIdx

def variableRow (p : Nat × Nat) : Domain := ([(p.1,false),(p.1,true)],p.2+4)

def exterior (f : CNF Nat) : List Domain := (sites f).map variableRow

def variableOffers (f : CNF Nat) : List Choice := options (exterior f)

def anchorRows : List Domain := [([(0,false)],1), ([(0,false)],2), ([(0,false)],3)]

def anchors : Triple := ((1,(0,false)),(2,(0,false)),(3,(0,false)))

def privateVals : List Lit := [(0,false),(1,false),(2,false)]

def privateTriple : Witnesses := ((0,false),(1,false),(2,false))

def clauseVals (f : CNF Nat) : List Lit := (List.range f.length).map (·,true)

def pivot (f : CNF Nat) : Domain := (privateVals ++ clauseVals f,0)

def fits (f : CNF Nat) (w : Lit) (a : Choice) : Bool :=
  if a.1 < 4 then w.2 || w.1+1 != a.1
  else !w.2 || !(f.getD w.1 []).contains a.2

def admitsEdge (f : CNF Nat) (e : Choice × Choice) : Bool :=
  if e.1.1 == 0 then fits f e.1.2 e.2
  else if e.2.1 == 0 then fits f e.2.2 e.1
  else e.1.1 != e.2.1

def rows (f : CNF Nat) : List Domain := pivot f :: (anchorRows ++ exterior f)

def links (f : CNF Nat) (pool : List Choice) : Relation :=
  pool.flatMap fun a => (pool.filter fun b => admitsEdge f (a,b)).map (a,·)

def state (f : CNF Nat) : State := (rows f,links f (options (rows f)))

def data (f : CNF Nat) : Data :=
  let out := ChoiceHelly.project (state f) (pivot f)
  (((state f).2,pivot f),out.2,options out.1)

def localQuery (f : CNF Nat) : Data := narrow (trim (data f)) anchors privateTriple

set_option maxHeartbeats 6800000
set_option maxRecDepth 11000

private theorem in_sites {f : CNF Nat} {v i : Nat} : (v,i) ∈ sites f ↔ f.vars.dedup[i]? = some v := by
  exact List.mk_mem_zipIdx_iff_getElem?

private theorem sites_have_index {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) : ∃ i, (v,i) ∈ sites f := by
  have live : v ∈ f.vars.dedup := List.mem_dedup.mpr used
  rw [← List.zipIdx_map_fst (l := f.vars.dedup)] at live
  obtain ⟨⟨_,i⟩,here,rfl⟩ := List.mem_map.mp live
  exact ⟨i,here⟩

private theorem same_index {f : CNF Nat} {v w i : Nat} (a : (v,i) ∈ sites f) (b : (w,i) ∈ sites f) : v = w :=
  Option.some.inj ((in_sites.mp a).symm.trans (in_sites.mp b))

private theorem same_variable {f : CNF Nat} {v i j : Nat} (a : (v,i) ∈ sites f) (b : (v,j) ∈ sites f) : i = j := by
  have found := in_sites.mp a
  have hi := (List.getElem?_eq_some_iff.mp found).1
  exact (List.nodup_dedup _).eq_of_getElem?_eq hi (found.trans (in_sites.mp b).symm)

theorem variable_offer_iff {f : CNF Nat} {a : Choice} :
    a ∈ variableOffers f ↔ ∃ i, (a.2.1,i) ∈ sites f ∧ a.1 = i+4 := by
  constructor
  · intro live
    change a ∈ (exterior f).flatMap (fun d => d.1.map (offer d)) at live
    obtain ⟨d,hd,found⟩ := List.mem_flatMap.mp live
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp found
    obtain ⟨⟨v,i⟩,hi,rfl⟩ := List.mem_map.mp hd
    have same : l.1 = v := by
      rcases List.mem_pair.mp hl with h | h <;> exact congrArg Prod.fst h
    exact ⟨i,same.symm ▸ hi,rfl⟩
  · rintro ⟨i,hi,eq⟩
    have value : a.2 ∈ (variableRow (a.2.1,i)).1 := by
      rcases a with ⟨row,v,b⟩
      cases b <;> simp [variableRow]
    have entry := ChoicePair.offer_mem (List.mem_map_of_mem (f := variableRow) hi) value
    exact (show offer (variableRow (a.2.1,i)) a.2 = a from Prod.ext eq.symm rfl) ▸ entry

private theorem offer_is_variable {f : CNF Nat} {a : Choice} (ha : a ∈ variableOffers f) : 4 ≤ a.1 := by
  obtain ⟨i,_,eq⟩ := variable_offer_iff.mp ha
  omega

private def outsideOffers (f : CNF Nat) : List Choice := options (anchorRows ++ exterior f)

private theorem outside_mem {f : CNF Nat} {a : Choice} :
    a ∈ outsideOffers f ↔ a = anchors.1 ∨ a = anchors.2.1 ∨ a = anchors.2.2 ∨ a ∈ variableOffers f := by
  simp [outsideOffers,anchorRows,variableOffers,ChoicePair.options,ChoicePair.offer,anchors]

private theorem outside_pos {f : CNF Nat} {a : Choice} (ha : a ∈ outsideOffers f) : a.1 ≠ 0 := by
  rcases outside_mem.mp ha with rfl | rfl | rfl | ext
  · decide
  · decide
  · decide
  · have := offer_is_variable ext
    omega

private theorem outside_live {f : CNF Nat} {a : Choice} (ha : a ∈ outsideOffers f) : a ∈ options (rows f) := by
  simp only [rows,ChoicePair.options,List.flatMap_cons,List.mem_append]
  exact Or.inr ha

private theorem pivot_live {f : CNF Nat} {w : Lit} (hw : w ∈ (pivot f).1) :
    offer (pivot f) w ∈ options (rows f) := ChoicePair.offer_mem (by simp [rows]) hw

private theorem links_iff {f : CNF Nat} {pool : List Choice} {a b : Choice} :
    (a,b) ∈ links f pool ↔ a ∈ pool ∧ b ∈ pool ∧ admitsEdge f (a,b) = true := by
  constructor
  · intro h
    obtain ⟨x,hx,present⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp present
    cases eq
    exact ⟨hx,(List.mem_filter.mp hy).1,(List.mem_filter.mp hy).2⟩
  · rintro ⟨ha,hb,ok⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,ok⟩)⟩

theorem supports_exact {f : CNF Nat} {w : Lit} {a : Choice} (hw : w ∈ (pivot f).1)
    (ha : a ∈ outsideOffers f) : supports (data f).1 w a = fits f w a := by
  have pos := outside_pos ha
  have forw : admitsEdge f (offer (pivot f) w,a) = fits f w a := by
    simp [admitsEdge,offer,pivot]
  have back : admitsEdge f (a,offer (pivot f) w) = fits f w a := by
    simp [admitsEdge,offer,pivot,pos]
  apply Bool.eq_iff_iff.mpr
  change allowed (links f (options (rows f))) (offer (pivot f) w) a = true ↔ _
  simp only [allowed,Bool.and_eq_true,List.contains_iff_mem,links_iff,forw,back]
  have h1 := outside_live ha
  have h2 := pivot_live hw
  simp [h1,h2]

private theorem private_live (f : CNF Nat) (i : Nat) (bound : i < 3) : (i,false) ∈ (pivot f).1 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> simp [pivot,privateVals]

private theorem private_sees {f : CNF Nat} {a : Choice} (ha : a ∈ outsideOffers f) {i : Nat} (bound : i < 3) :
    supports (data f).1 (i,false) a = (i+1 != a.1) := by
  rw [supports_exact (private_live f i bound) ha]
  by_cases small : a.1 < 4
  · simp [fits,small]
  · have ne : i+1 ≠ a.1 := by omega
    simp [fits,small,ne]

private theorem avoid_two (a b : Nat) : ∃ i < 3, i+1 ≠ a ∧ i+1 ≠ b := by
  by_cases first : 1 ≠ a ∧ 1 ≠ b
  · exact ⟨0,by decide,first⟩
  by_cases second : 2 ≠ a ∧ 2 ≠ b
  · exact ⟨1,by decide,second⟩
  have triedOne : 1 = a ∨ 1 = b := by tauto
  have triedTwo : 2 = a ∨ 2 = b := by tauto
  exact ⟨2,by decide,by omega⟩

private theorem exterior_coherent {f : CNF Nat} {a b : Choice} (ha : a ∈ outsideOffers f) (hb : b ∈ outsideOffers f) :
    coherent (data f).2.1 a b = true ↔ a = b ∨ a.1 ≠ b.1 := by
  by_cases same : a.1 = b.1
  · simp [coherent,same]
    exact ⟨fun h => Prod.ext same h,fun h => congrArg Prod.snd h⟩
  · have ab : admitsEdge f (a,b) = true := by simp [admitsEdge,outside_pos ha,outside_pos hb,same]
    have ba : admitsEdge f (b,a) = true := by simp [admitsEdge,outside_pos ha,outside_pos hb,Ne.symm same]
    have edge : allowed (state f).2 a b = true := by
      change allowed (links f (options (rows f))) a b = true
      simp [allowed,links_iff,outside_live ha,outside_live hb,ab,ba]
    obtain ⟨i,low,left,right⟩ := avoid_two a.1 b.1
    have witness : joint (state f).2 (pivot f) a b = true := by
      apply List.any_eq_true.mpr
      refine ⟨(i,false),private_live f i low,?_⟩
      change (supports (data f).1 (i,false) a && supports (data f).1 (i,false) b) = true
      simp [private_sees ha low,private_sees hb low,left,right]
    have after : allowed (data f).2.1 a b = true := by
      change allowed (constrain (state f).2 (pivot f)) a b = true
      exact (allowed_constrain ..).mpr ⟨edge,witness⟩
    simp [coherent,same,after]

private theorem pivot_others (f : CNF Nat) : others (rows f) (pivot f) = anchorRows ++ exterior f := by
  have hx : ∀ d ∈ exterior f, (d.2 != (pivot f).2) = true := by
    intro d hd
    obtain ⟨⟨v,i⟩,_,rfl⟩ := List.mem_map.mp hd
    simp [variableRow,pivot]
  have kept : (exterior f).filter (fun d => d.2 != (pivot f).2) = exterior f := by
    simpa only [List.filter_true] using List.filter_congr (q := fun _ => true) hx
  change (exterior f).filter (fun d => d.2 != 0) = exterior f at kept
  simp [others,rows,anchorRows,pivot,kept]

theorem projected_pool {f : CNF Nat} {a : Choice} : a ∈ (data f).2.2 ↔ a ∈ outsideOffers f := by
  change a ∈ options (ChoiceHelly.project (state f) (pivot f)).1 ↔ _
  rw [Local.projected_option]
  change (a ∈ options (others (rows f) (pivot f)) ∧ support (state f).2 (pivot f) a = true) ↔ _
  rw [pivot_others]
  apply and_iff_left_of_imp
  intro ha
  obtain ⟨i,low,seen,_⟩ := avoid_two a.1 a.1
  exact List.any_eq_true.mpr ⟨(i,false),private_live f i low, (private_sees ha low).trans (by simp [seen])⟩

private theorem anchor_mem (f : CNF Nat) :
    anchors.1 ∈ outsideOffers f ∧ anchors.2.1 ∈ outsideOffers f ∧ anchors.2.2 ∈ outsideOffers f := by
  simp [outside_mem]

theorem anchors_linked (f : CNF Nat) : Anchored.linked (trim (data f)).2.1 anchors = true := by
  obtain ⟨a,b,c⟩ := anchor_mem f
  have ab := (exterior_coherent a b).mpr (Or.inr (by decide))
  have ac := (exterior_coherent a c).mpr (Or.inr (by decide))
  have bc := (exterior_coherent b c).mpr (Or.inr (by decide))
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Anchored.link_of_coherent (by decide) ab,Anchored.link_of_coherent (by decide) ac⟩,
      Anchored.link_of_coherent (by decide) bc⟩

theorem anchors_private (f : CNF Nat) : privateWitnesses (trim (data f)).1 anchors privateTriple = true := by
  obtain ⟨a,b,c⟩ := anchor_mem f
  change privateWitnesses (data f).1 anchors privateTriple = true
  simp only [privateWitnesses,excludes,privateTriple,private_sees a (by decide : 0 < 3),
    private_sees a (by decide : 1 < 3),private_sees a (by decide : 2 < 3),
    private_sees b (by decide : 0 < 3),private_sees b (by decide : 1 < 3),private_sees b (by decide : 2 < 3),
    private_sees c (by decide : 0 < 3),private_sees c (by decide : 1 < 3),private_sees c (by decide : 2 < 3)]
  rfl

theorem anchors_in_trim (f : CNF Nat) :
    anchors.1 ∈ (trim (data f)).2.2 ∧ anchors.2.1 ∈ (trim (data f)).2.2 ∧ anchors.2.2 ∈ (trim (data f)).2.2 := by
  obtain ⟨a,b,c⟩ := anchor_mem f
  have showAnchor (x : Choice) (hx : x ∈ outsideOffers f) (i : Nat) (hi : i < 3) (eq : x.1 = i+1) :
      x ∈ (trim (data f)).2.2 := List.mem_filter.mpr ⟨projected_pool.mpr hx,
        List.any_eq_true.mpr ⟨(i,false),private_live f i hi,by simp [private_sees hx hi,eq]⟩⟩
  exact ⟨showAnchor _ a 0 (by decide) rfl,showAnchor _ b 1 (by decide) rfl,showAnchor _ c 2 (by decide) rfl⟩

private theorem fits_anchors {f : CNF Nat} {w : Lit} (hw : w ∈ (pivot f).1) :
    fitsTriple (data f).1 w anchors = w.2 := by
  obtain ⟨a,b,c⟩ := anchor_mem f
  rcases w with ⟨i,bit⟩
  cases bit with
  | false =>
    have mem : (i,false) ∈ privateVals := by simpa [pivot,clauseVals] using hw
    have low : i < 3 := by simp [privateVals] at mem; omega
    simp only [fitsTriple,private_sees a low,private_sees b low,private_sees c low]
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> rfl
  | true =>
    simp only [fitsTriple,supports_exact hw a,supports_exact hw b,supports_exact hw c]
    rfl

theorem query_values (f : CNF Nat) : (localQuery f).1.2.1 = clauseVals f := by
  change ((pivot f).1.filter (fun w => fitsTriple (data f).1 w anchors)) = _
  have eq := List.filter_congr (l := (pivot f).1) (q := Prod.snd) (fun _ hw => fits_anchors hw)
  rw [eq]
  simp [pivot,privateVals,clauseVals,List.filter_map,Function.comp_def]

private theorem kept_iff_variable {f : CNF Nat} {a : Choice} (ha : a ∈ outsideOffers f) :
    keepTail (trim (data f)) anchors privateTriple a = true ↔ a ∈ variableOffers f := by
  rcases outside_mem.mp ha with rfl | rfl | rfl | ext
  · have no : supports (data f).1 (0,false) anchors.1 = false := (private_sees ha (by decide)).trans rfl
    refine iff_of_false (by simp [keepTail,meets,trim,privateTriple,no]) (fun h => ?_)
    have h := offer_is_variable h
    contradiction
  · have no : supports (data f).1 (1,false) anchors.2.1 = false := (private_sees ha (by decide)).trans rfl
    refine iff_of_false (by simp [keepTail,meets,trim,privateTriple,no]) (fun h => ?_)
    have h := offer_is_variable h
    contradiction
  · have no : supports (data f).1 (2,false) anchors.2.2 = false := (private_sees ha (by decide)).trans rfl
    refine iff_of_false (by simp [keepTail,meets,trim,privateTriple,no]) (fun h => ?_)
    have h := offer_is_variable h
    contradiction
  · have low := offer_is_variable ext
    have ne₁ : (anchors.1).1 ≠ a.1 := by change 1 ≠ a.1; omega
    have ne₂ : (anchors.2.1).1 ≠ a.1 := by change 2 ≠ a.1; omega
    have ne₃ : (anchors.2.2).1 ≠ a.1 := by change 3 ≠ a.1; omega
    obtain ⟨x,y,z⟩ := anchor_mem f
    have ax := (exterior_coherent x ha).mpr (Or.inr ne₁)
    have ay := (exterior_coherent y ha).mpr (Or.inr ne₂)
    have az := (exterior_coherent z ha).mpr (Or.inr ne₃)
    simp only [keepTail,Anchored.around,meets,trim,privateTriple,ax,ay,az,
      private_sees ha (by decide : 0 < 3),private_sees ha (by decide : 1 < 3),private_sees ha (by decide : 2 < 3)]
    simp [show 1 ≠ a.1 by omega,show 2 ≠ a.1 by omega,show 3 ≠ a.1 by omega, ext]

theorem query_pool {f : CNF Nat} {a : Choice} :
    a ∈ (localQuery f).2.2 ↔ a ∈ variableOffers f ∧ constraining (data f) a = true := by
  change a ∈ ((data f).2.2.filter (constraining (data f))).filter
    (keepTail (trim (data f)) anchors privateTriple) ↔ _
  simp only [List.mem_filter,projected_pool]
  constructor
  · rintro ⟨⟨outside,trimmed⟩,tail⟩
    exact ⟨(kept_iff_variable outside).mp tail,trimmed⟩
  · rintro ⟨external,trimmed⟩
    have outside := outside_mem.mpr (Or.inr (Or.inr (Or.inr external)))
    exact ⟨⟨outside,trimmed⟩,(kept_iff_variable outside).mpr external⟩

theorem query_shape (f : CNF Nat) : shape (localQuery f) (tagged (localQuery f)) = true := by
  apply Controls.shape_of_multipartite (fun a => a.1)
  intro a ha b hb
  have live {a : Choice} (found : a ∈ (localQuery f).2.2) : a ∈ outsideOffers f :=
    outside_mem.mpr (Or.inr (Or.inr (Or.inr (query_pool.mp found).1)))
  exact exterior_coherent (live ha) (live hb)

private theorem clause_support {f : CNF Nat} {a : Choice} (ha : a ∈ variableOffers f) {j : Nat} (hj : j < f.length) :
    supports (localQuery f).1 (j,true) a = !(f.getD j []).contains a.2 := by
  have outside := outside_mem.mpr (Or.inr (Or.inr (Or.inr ha)))
  have hw : (j,true) ∈ (pivot f).1 := List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hj))
  change supports (data f).1 (j,true) a = _
  rw [supports_exact hw outside]
  simp [fits,show ¬ a.1 < 4 from Nat.not_lt.mpr (offer_is_variable ha)]

theorem clause_support_iff {f : CNF Nat} {a : Choice} (ha : a ∈ (localQuery f).2.2) {j : Nat} (hj : j < f.length) :
    supports (localQuery f).1 (j,true) a = true ↔ a.2 ∉ f[j] := by
  simp [clause_support (query_pool.mp ha).1 hj,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem offer_of_literal {f : CNF Nat} {j : Nat} (hj : j < f.length) {l : Lit} (seen : l ∈ f[j]) :
    ∃ a ∈ (localQuery f).2.2, a.2 = l := by
  have used : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨f[j],List.getElem_mem hj,l.2,seen⟩
  obtain ⟨i,hi⟩ := sites_have_index used
  let a : Choice := (i+4,l)
  have external : a ∈ variableOffers f := variable_offer_iff.mpr ⟨i,hi,rfl⟩
  refine ⟨a,query_pool.mpr ⟨external,?_⟩,rfl⟩
  apply List.any_eq_true.mpr
  refine ⟨(j,true),List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hj)),?_⟩
  change (!supports (localQuery f).1 (j,true) a) = true
  rw [clause_support external hj]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,a,seen]

theorem same_id_of_variable {f : CNF Nat} {a b : Choice}
    (ha : a ∈ (localQuery f).2.2) (hb : b ∈ (localQuery f).2.2) (same : a.2.1 = b.2.1) : a.1 = b.1 := by
  obtain ⟨i,hi,ai⟩ := variable_offer_iff.mp (query_pool.mp ha).1
  obtain ⟨j,hj,bj⟩ := variable_offer_iff.mp (query_pool.mp hb).1
  have ij : i = j := same_variable hi (same.symm ▸ hj)
  omega

private def assignment (q : List Choice) (v : Nat) : Bool := (q.map Prod.snd).contains (v,true)

private theorem agrees {f : CNF Nat} {q : List Choice} (live : ∀ a ∈ q, a ∈ variableOffers f)
    (fit : ∀ a ∈ q, ∀ b ∈ q, coherent (localQuery f).2.1 a b = true) {a : Choice} (ha : a ∈ q) :
    assignment q a.2.1 = a.2.2 := by
  rcases a with ⟨i,v,b⟩
  cases b with
  | true => exact List.contains_iff_mem.mpr (List.mem_map_of_mem ha)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨⟨j,w,c⟩,other,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    change (w,c) = (v,true) at eq
    cases eq
    obtain ⟨p,hp,ix⟩ := variable_offer_iff.mp (live _ ha)
    obtain ⟨r,hr,jx⟩ := variable_offer_iff.mp (live _ other)
    have same : i = j := ix.trans (congrArg (·+4) (same_variable hp hr)) |>.trans jx.symm
    have ok := fit _ ha _ other
    simp [coherent,same] at ok

private def pickAssignment (f : CNF Nat) (u : Nat → Bool) : List Choice :=
  (sites f).map (fun p => (p.2+4,(p.1,u p.1)))

theorem uncovered_iff_satisfiable (f : CNF Nat) : ¬ AllCoherent (localQuery f) ↔ f.Satisfiable := by
  classical
  constructor
  · intro failed
    unfold AllCoherent at failed
    push Not at failed
    obtain ⟨q,live,fit,failed⟩ := failed
    have used (a : Choice) (ha : a ∈ q) := (query_pool.mp (live a ha)).1
    refine ⟨assignment q,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro row hr
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hr
    by_contra bad
    apply failed
    have menu : (j,true) ∈ (localQuery f).1.2.1 := by
      rw [query_values]
      exact List.mem_map_of_mem (List.mem_range.mpr hj)
    refine ⟨(j,true),menu,fun a ha => ?_⟩
    rw [clause_support (used a ha) hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,Option.getD_some,eq]
    have absent : a.2 ∉ row := fun lit =>
      bad ((Clause.eval_eq_true_iff ..).mpr ⟨a.2,lit,agrees used fit ha⟩)
    simp [absent]
  · rintro ⟨u,model⟩ all
    let q := (pickAssignment f u).filter (constraining (data f))
    have fromPick {a : Choice} (ha : a ∈ q) : a ∈ variableOffers f ∧ a.2.2 = u a.2.1 := by
      obtain ⟨⟨v,i⟩,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
      exact ⟨variable_offer_iff.mpr ⟨i,hi,rfl⟩,rfl⟩
    have live (a : Choice) (ha : a ∈ q) := query_pool.mpr ⟨(fromPick ha).1,(List.mem_filter.mp ha).2⟩
    have fit (a : Choice) (ha : a ∈ q) (b : Choice) (hb : b ∈ q) : coherent (localQuery f).2.1 a b = true := by
      obtain ⟨i,ai,ar⟩ := variable_offer_iff.mp (fromPick ha).1
      obtain ⟨j,bj,br⟩ := variable_offer_iff.mp (fromPick hb).1
      have pa := outside_mem.mpr (Or.inr (Or.inr (Or.inr (fromPick ha).1)))
      have pb := outside_mem.mpr (Or.inr (Or.inr (Or.inr (fromPick hb).1)))
      apply (exterior_coherent pa pb).mpr
      by_cases h : a.1 = b.1
      · have same : i = j := by omega
        subst j
        have names := same_index ai bj
        exact Or.inl (Prod.ext h (Prod.ext names (by rw [(fromPick ha).2,(fromPick hb).2,names])))
      · exact Or.inr h
    obtain ⟨w,hw,covers⟩ := all q live fit
    rw [query_values] at hw
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
    have range := List.mem_range.mp hj
    let row := f[j]
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp model row (List.getElem_mem range))
    have used : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨row,List.getElem_mem range,l.2,hl⟩
    obtain ⟨i,hi⟩ := sites_have_index used
    let a : Choice := (i+4,(l.1,u l.1))
    have va : a ∈ variableOffers f := variable_offer_iff.mpr ⟨i,hi,rfl⟩
    have notSupp : supports (localQuery f).1 (j,true) a = false := by
      have hlit : a.2 = l := Prod.ext rfl hit
      simp [clause_support va range,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem range,
        hlit,show f[j] = row from rfl,hl]
    have active : constraining (data f) a = true := List.any_eq_true.mpr
      ⟨(j,true), List.mem_append_right _ (List.mem_map_of_mem hj), by
        change (!supports (localQuery f).1 (j,true) a) = true
        simp [notSupp]⟩
    have aq : a ∈ q := List.mem_filter.mpr ⟨List.mem_map_of_mem hi,active⟩
    exact Bool.false_ne_true (notSupp.symm.trans (covers a aq))

def reduce (f : CNF Nat) : Data := localQuery (legalize f)

theorem reduction_exact (f : CNF Nat) : ¬ AllCoherent (reduce f) ↔ f ∈ ThreeSAT :=
  (uncovered_iff_satisfiable _).trans (legalize_exact f)

theorem reduced_compress_exact (f : CNF Nat) :
    ¬ AllCoherent (MaximalSupports.compress (reduce f)) ↔ f ∈ ThreeSAT :=
  (not_congr (MaximalSupports.compress_all_coherent _)).trans (reduction_exact f)

theorem reduced_compress_shape (f : CNF Nat) :
    shape (MaximalSupports.compress (reduce f)) (tagged (MaximalSupports.compress (reduce f))) = true := by
  exact query_shape _

theorem uncovered_event_rejects {solve : Data → Triple → Witnesses → Bool}
    (sound : ∀ {d t z}, solve d t z = true → TailLift d t z) {f : CNF Nat}
    (sat : f.Satisfiable) : checkWith solve (data f) = false := by
  apply Bool.eq_false_iff.mpr
  intro passed
  have covers := checks_tails_of_check_with sound passed
  obtain ⟨a,b,c⟩ := anchors_in_trim f
  have lift := covers anchors.1 a anchors.2.1 b anchors.2.2 c (anchors_linked f)
    (0,false) (private_live f 0 (by decide)) (1,false) (private_live f 1 (by decide))
    (2,false) (private_live f 2 (by decide)) (anchors_private f)
  exact (uncovered_iff_satisfiable f).mpr sat (narrow_exact.mpr lift)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier
