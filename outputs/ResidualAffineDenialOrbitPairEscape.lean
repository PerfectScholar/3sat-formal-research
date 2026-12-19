import ResidualAffineDenialOrbitSparseHull

/-! A constant column on a singleton coordinate supplies one literal that
avoids the whole table. If distinct such literals can be chosen after
omitting any one variable, the pair has no new affine consequence. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (twist twist_holds)

set_option maxHeartbeats 4200000
set_option maxRecDepth 23000

def read (w : Word) (i : Nat) : Bool := w.getD i false

def constant (ws : List Word) (i : Nat) : Bool := ws.all fun w => read w i == read (ws.headD []) i

def candidate (ws : List Word) (e : Eqn) (i : Nat) : Option Nat :=
  if e.vars.length == 1 && constant ws i then some (e.vars.headD 0) else none

def names (t : Table) : List Nat :=
  t.1.zipIdx.filterMap fun p => candidate t.2 p.1 p.2

def available (F : Equations) (t : Table) : List Nat :=
  ((names t).filter fun v => !(XORSAT.labels F).contains v).dedup

def enough (l r : List Nat) : Bool :=
  decide (2 ≤ l.length) && decide (2 ≤ r.length) && decide (3 ≤ (l ++ r).dedup.length)

def certifies (p : PairHull.Input) : Bool :=
  if p.2.1 == p.2.2 then decide (2 ≤ (available p.1 p.2.1).length)
  else enough (available p.1 p.2.1) (available p.1 p.2.2)

theorem name_escapes {t : Table} {v : Nat} (used : v ∈ names t) :
    ∃ b : Bool, ∀ a : Assignment, a v = b → signature t.1 a ∉ t.2 := by
  obtain ⟨⟨e,i⟩,where_,hit⟩ := List.mem_filterMap.mp used
  obtain ⟨bound,current⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp where_)
  unfold candidate at hit
  split at hit
  · rename_i good
    obtain ⟨one,same⟩ := Bool.and_eq_true_iff.mp good
    have that := List.length_eq_one_iff.mp (beq_iff_eq.mp one)
    obtain ⟨u,decl⟩ := that
    have var : u = v := by
      rw [decl] at hit
      exact Option.some.inj hit
    have row : e.vars = [v] := var ▸ decl
    refine ⟨!read (t.2.headD []) i,?_⟩
    intro a bit present
    have stable := beq_iff_eq.mp (List.all_eq_true.mp same _ present)
    have actual : read (signature t.1 a) i = a v := by
      simp [read,List.getD_eq_getElem?_getD,signature,List.getElem?_map,List.getElem?_eq_getElem bound,current,reading,row]
    exact (Bool.not_ne_self _ (bit.symm.trans (actual.symm.trans stable)))
  · contradiction

private theorem mem_available {F : Equations} {t : Table} {v : Nat} (used : v ∈ available F t) :
    v ∈ names t ∧ v ∉ XORSAT.labels F := by
  simpa [available] using used

private theorem survives_write {F : Equations} {a : Assignment} (fit : F.Holds a)
    {v : Nat} (free : v ∉ XORSAT.labels F) (b : Bool) : F.Holds (Function.update a v b) := by
  intro e he
  have equal : e.vars.map (Function.update a v b) = e.vars.map a := by
    apply List.map_congr_left
    intro u hu
    have apart : u ≠ v := fun same => free (same ▸ XORSAT.mem_labels.mpr ⟨e,he,hu⟩)
    exact Function.update_of_ne apart _ _
  simpa only [AffineEquation.Holds,equal] using fit e he

private theorem choose_distinct {L R : Finset Nat} (boundsL : 2 ≤ L.card) (boundsR : 2 ≤ R.card)
    (total : 3 ≤ (L ∪ R).card) (skip : Nat) :
    ∃ u ∈ L, ∃ v ∈ R, u ≠ skip ∧ v ≠ skip ∧ u ≠ v := by
  classical
  have pick (T : Finset Nat) (size : 2 ≤ T.card) : ∃ v ∈ T, v ≠ skip := by
    by_contra absent
    have small : T ⊆ {skip} := fun v hv => Finset.mem_singleton.mpr (by
      by_contra diff
      exact absent ⟨v,hv,diff⟩)
    have count := Finset.card_le_card small
    simp at count
    omega
  obtain ⟨u,hu,vu⟩ := pick L boundsL
  obtain ⟨v,hv,vv⟩ := pick R boundsR
  by_contra apart
  have same : u = v := by
    by_contra neq
    exact apart ⟨u,hu,v,hv,vu,vv,neq⟩
  have small : L ∪ R ⊆ {skip,u} := by
    intro z hz
    by_cases atSkip : z = skip
    · simp [atSkip]
    have here : z = u := by
      by_contra diff
      rcases Finset.mem_union.mp hz with left | right
      · exact apart ⟨z,left,v,hv,atSkip,vv,by rwa [← same]⟩
      · exact apart ⟨u,hu,z,right,vu,atSkip,Ne.symm diff⟩
    simp [here]
  have count := Finset.card_le_card small
  have width : ({skip,u} : Finset Nat).card = 2 := by simp [Ne.symm vu]
  omega

theorem reserve {l r : List Nat} (nl : l.Nodup) (nr : r.Nodup) (fit : enough l r = true) (skip : Nat) :
    ∃ u ∈ l, ∃ v ∈ r, u ≠ skip ∧ v ≠ skip ∧ u ≠ v := by
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq] at fit
  obtain ⟨⟨left,right⟩,total⟩ := fit
  have total' : 3 ≤ (l.toFinset ∪ r.toFinset).card := by
    rw [← List.toFinset_append,← List.toFinset_dedup, List.toFinset_card_of_nodup (List.nodup_dedup _)]
    exact total
  obtain ⟨u,hu,v,hv,data⟩ := choose_distinct
    ((List.toFinset_card_of_nodup nl).symm ▸ left) ((List.toFinset_card_of_nodup nr).symm ▸ right) total' skip
  exact ⟨u,List.mem_toFinset.mp hu,v,List.mem_toFinset.mp hv,data⟩

private theorem set_two {p : PairHull.Input} {u v : Nat}
    (left : u ∈ available p.1 p.2.1) (right : v ∈ available p.1 p.2.2) (diff : u ≠ v) :
    ∃ b c : Bool, ∀ a : Assignment, p.1.Holds a → PairHull.Models p (Function.update (Function.update a u b) v c) := by
  obtain ⟨first,freeU⟩ := mem_available left
  obtain ⟨second,freeV⟩ := mem_available right
  obtain ⟨b,avoidL⟩ := name_escapes first
  obtain ⟨c,avoidR⟩ := name_escapes second
  refine ⟨b,c,fun a fit => ⟨survives_write (survives_write fit freeU b) freeV c,?_ ,?_⟩⟩
  · exact avoidL _ (by simp [diff])
  · exact avoidR _ (by simp)

private theorem points {p : PairHull.Input}
    (cert : enough (available p.1 p.2.1) (available p.1 p.2.2) = true) {base : Assignment}
    (fit : p.1.Holds base) (v : Nat) (free : v ∉ XORSAT.labels p.1) :
    ∃ lo hi : Assignment, PairHull.Models p lo ∧ PairHull.Models p hi ∧
      lo v = false ∧ hi v = true ∧ ∀ w, w ≠ v → lo w = hi w := by
  obtain ⟨u,hu,t,ht,us,ts,sep⟩ := reserve (List.nodup_dedup _) (List.nodup_dedup _) cert v
  obtain ⟨b,c,holds⟩ := set_two hu ht sep
  let make (val : Bool) := Function.update (Function.update (Function.update base v val) u b) t c
  refine ⟨make false,make true,holds _ (survives_write fit free _),holds _ (survives_write fit free _),?_,?_,?_⟩
  · simp [make,Ne.symm us,Ne.symm ts]
  · simp [make,Ne.symm us,Ne.symm ts]
  · intro w other
    by_cases atU : w = u
    · subst w
      simp [make,sep]
    · by_cases atT : w = t
      · subst w
        simp [make]
      · simp [make,other,atU,atT]

private theorem restore {p : PairHull.Input} {G : Equations}
    (closed : ∀ a, PairHull.Models p a → G.Holds a) {a : Assignment}
    (old : G.Holds a) {v : Nat} (value : Bool)
    (edge : ∃ lo hi : Assignment, PairHull.Models p lo ∧ PairHull.Models p hi ∧
      lo v = false ∧ hi v = true ∧ ∀ w, w ≠ v → lo w = hi w) :
    G.Holds (Function.update a v value) := by
  by_cases same : a v = value
  · rw [← same,Function.update_eq_self]; exact old
  · obtain ⟨lo,hi,hl,hh,low,high,agree⟩ := edge
    have combine := twist_holds old (closed lo hl) (closed hi hh)
    have equal : twist a lo hi = Function.update a v value := by
      funext w
      by_cases isV : w = v
      · subst w
        simp only [twist,low,high,Function.update_self]
        cases bit : a v <;> cases value <;> simp [bit,Bool.add_eq_xor] at same ⊢
      · simp only [twist,agree w isV,Function.update_of_ne isV]
        cases a w <;> cases hi w <;> rfl
    exact equal ▸ combine

private theorem distinct_choices_exact {p : PairHull.Input}
    (cert : enough (available p.1 p.2.1) (available p.1 p.2.2) = true) (G : Equations) :
    (∀ a, PairHull.Models p a → G.Holds a) ↔ ∀ a, p.1.Holds a → G.Holds a := by
  refine ⟨?_,fun closed a model => closed a model.1⟩
  intro closed a base
  obtain ⟨u,hu,v,hv,_,_,sep⟩ := reserve (List.nodup_dedup _) (List.nodup_dedup _) cert 0
  obtain ⟨b,c,on⟩ := set_two hu hv sep
  have freeU := (mem_available hu).2
  have freeV := (mem_available hv).2
  let y := Function.update a u b
  have baseY : p.1.Holds y := survives_write base freeU b
  let seed := Function.update y v c
  have old : G.Holds seed := closed seed (on a base)
  have unpinV := restore closed old (y v) (points cert (survives_write baseY freeV c) v freeV)
  have stage : G.Holds y := by simpa only [seed,Function.update_idem,Function.update_eq_self] using unpinV
  have unpinU := restore closed stage (a u) (points cert baseY u freeU)
  simpa only [y,Function.update_idem,Function.update_eq_self] using unpinU

private theorem avoid_one {F : Equations} {t : Table} (two : 2 ≤ (available F t).length) (skip : Nat) :
    ∃ u ∈ available F t, u ≠ skip := by
  classical
  by_contra no
  let U := (available F t).toFinset
  have small : U ⊆ {skip} := fun u hu => Finset.mem_singleton.mpr (by
    by_contra neq
    exact no ⟨u,List.mem_toFinset.mp hu,neq⟩)
  have bound := Finset.card_le_card small
  change (available F t).toFinset.card ≤ _ at bound
  have distinct : (available F t).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup distinct,Finset.card_singleton] at bound
  omega

theorem shared_choice_exact {F : Equations} {t : Table} (two : 2 ≤ (available F t).length) (G : Equations) :
    (∀ a, PairHull.Models (F,(t,t)) a → G.Holds a) ↔ ∀ a, F.Holds a → G.Holds a := by
  refine ⟨?_,fun closed a model => closed a model.1⟩
  intro closed a base
  obtain ⟨u,hu,_⟩ := avoid_one two 0
  obtain ⟨used,freeU⟩ := mem_available hu
  obtain ⟨b,escapes⟩ := name_escapes used
  let seed := Function.update a u b
  have still : F.Holds seed := survives_write base freeU b
  have off : signature t.1 seed ∉ t.2 := escapes seed (by simp [seed])
  obtain ⟨v,hv,diff⟩ := avoid_one two u
  obtain ⟨usedV,freeV⟩ := mem_available hv
  obtain ⟨c,other⟩ := name_escapes usedV
  let make val := Function.update (Function.update seed u val) v c
  have both (val : Bool) : PairHull.Models (F,(t,t)) (make val) := by
    have off' := other (make val) (by simp [make])
    exact ⟨survives_write (survives_write still freeU val) freeV c,off',off'⟩
  have edge : ∃ lo hi : Assignment, PairHull.Models (F,(t,t)) lo ∧ PairHull.Models (F,(t,t)) hi ∧
      lo u = false ∧ hi u = true ∧ ∀ w, w ≠ u → lo w = hi w := by
    refine ⟨make false,make true,both false,both true,?_,?_,?_⟩
    · simp [make,Ne.symm diff]
    · simp [make,Ne.symm diff]
    · intro w apart
      by_cases atV : w = v
      · subst w; simp [make]
      · simp [make,apart,atV]
  have unpin := restore (p := (F,(t,t))) closed (closed seed ⟨still,off,off⟩) (a u) edge
  simpa only [seed,Function.update_idem,Function.update_eq_self] using unpin

theorem affine_exact {p : PairHull.Input} (cert : certifies p = true) (G : Equations) :
    (∀ a, PairHull.Models p a → G.Holds a) ↔ ∀ a, p.1.Holds a → G.Holds a := by
  rcases p with ⟨F,l,r⟩
  unfold certifies at cert
  split at cert
  · rename_i same
    have eq : l = r := beq_iff_eq.mp same
    subst r
    exact shared_choice_exact (of_decide_eq_true cert) G
  · exact distinct_choices_exact cert G

#print axioms name_escapes
#print axioms reserve
#print axioms shared_choice_exact
#print axioms affine_exact

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairEscape
