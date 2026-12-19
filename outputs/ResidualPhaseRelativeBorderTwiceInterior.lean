import ResidualPhaseRelativeBorderNeutralCycle
import ResidualNAEColorExtension
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A triple region with two adjustable names per edge and at most two uses per adjustable name. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior

open Cslib.Logic.PL
open NAE (Hypergraph ThreeUniform Mixed Coloring Agrees)
open NeutralCycle (Gate left right port inside ports)

def UsesAtMostTwo (edges : Hypergraph) (domain : Finset Nat) : Prop :=
  ∀ v∈domain, (edges.filter (v∈·)).card≤2

private structure PairIn (e domain : Finset Nat) where
  fst : Nat
  snd : Nat
  first : fst∈e∩domain
  second : snd∈e∩domain
  distinct : fst≠snd

private def pickedGraph {edges : Hypergraph} {domain : Finset Nat}
    (pick : ∀ e : ↥edges, PairIn e.val domain) : SimpleGraph Nat where
  Adj a b := ∃ e : ↥edges, ((pick e).fst=a ∧ (pick e).snd=b) ∨
    ((pick e).fst=b ∧ (pick e).snd=a)
  symm := ⟨by
    intro _ _
    rintro ⟨e,forward | backward⟩
    · exact ⟨e,.inr forward⟩
    · exact ⟨e,.inl backward⟩⟩
  loopless := ⟨by
    intro _
    rintro ⟨e,⟨first,second⟩ | ⟨first,second⟩⟩ <;>
      exact (pick e).distinct (first.trans second.symm)⟩

private theorem forced_edges {edges : Hypergraph} {domain : Finset Nat}
    (bounded : UsesAtMostTwo edges domain) {v : Nat} (hv : v∈domain)
    {e q : ↥edges} (eAt : v∈e.val) (qAt : v∈q.val) (diff : e≠q)
    {r : Finset Nat} (used : r∈edges) (rAt : v∈r) : r=e.val ∨ r=q.val := by
  have other : e.val≠q.val := fun h => diff (Subtype.ext h)
  have sub : ({e.val,q.val} : Hypergraph) ⊆ edges.filter (v∈·) := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨e.property,eAt⟩
    · exact Finset.mem_filter.mpr ⟨q.property,qAt⟩
  have pairCard : ({e.val,q.val} : Hypergraph).card=2 := by simp [other]
  have equal := Finset.eq_of_subset_of_card_le sub (pairCard.symm ▸ bounded _ hv)
  have found : r∈({e.val,q.val} : Hypergraph) := equal.symm ▸ Finset.mem_filter.mpr ⟨used,rAt⟩
  simpa using found

private theorem mixed_of_eval {g : Gate} {a : Nat → Bool} (ok : (NeutralCycle.gateRows g).eval a=true) :
    Mixed {left g,right g,port g} a := by
  have witness (b : Bool) : ∃ v∈({left g,right g,port g} : Finset Nat), a v=b := by
    have localRow : NeutralCycle.signed g b∈NeutralCycle.gateRows g := by cases b <;> simp [NeutralCycle.gateRows]
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ok _ localRow)
    simp only [NeutralCycle.signed,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨left g,by simp,yes⟩
    · exact ⟨right g,by simp,yes⟩
    · exact ⟨port g,by simp,yes⟩
  obtain ⟨x,hx,on⟩ := witness true
  obtain ⟨y,hy,off⟩ := witness false
  exact ⟨x,hx,y,hy,on,off⟩

private theorem cycle_slice {edges : Hypergraph} {domain : Finset Nat}
    (uniform : ThreeUniform edges) (bounded : UsesAtMostTwo edges domain)
    (pick : ∀ e : ↥edges, PairIn e.val domain) {z : Nat}
    (walk : (pickedGraph pick).Walk z z) (cyclic : walk.IsCycle) :
    ∃ used : Hypergraph, used⊆edges ∧ used.Nonempty ∧
      ∀ a : Nat → Bool, ∃ b : Nat → Bool, (∀ v∉domain, b v=a v) ∧
        Coloring used b ∧ ∀ e∈edges\used, Agrees e a b := by
  classical
  let G := pickedGraph pick
  let carrier (d : G.Dart) : ↥edges := Classical.choose d.adj
  have endpoints (d : G.Dart) :
      ((pick (carrier d)).fst=d.fst ∧ (pick (carrier d)).snd=d.snd) ∨
      ((pick (carrier d)).fst=d.snd ∧ (pick (carrier d)).snd=d.fst) := Classical.choose_spec d.adj
  have members (d : G.Dart) : d.fst∈(carrier d).val∩domain ∧ d.snd∈(carrier d).val∩domain := by
    rcases endpoints d with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨l ▸ (pick (carrier d)).first,r ▸ (pick (carrier d)).second⟩
    · exact ⟨r ▸ (pick (carrier d)).second,l ▸ (pick (carrier d)).first⟩
  have edgeIs (d : G.Dart) : d.edge=s((pick (carrier d)).fst,(pick (carrier d)).snd) := by
    rw [← d.sym2Mk_fst_snd]
    rcases endpoints d with ⟨l,r⟩ | ⟨l,r⟩
    · rw [l,r]
    · rw [l,r]
      exact Sym2.eq_swap
  have distinct (d t : G.Dart) (hd : d∈walk.darts) (ht : t∈walk.darts) (diff : d≠t) :
      carrier d≠carrier t := by
    intro same
    apply diff
    exact List.inj_on_of_nodup_map (by rw [← SimpleGraph.Walk.edges_eq_map_darts]; exact cyclic.isTrail.edges_nodup)
      hd ht (by rw [edgeIs,edgeIs,same])
  have third (d : G.Dart) :
      ∃ w∈(carrier d).val, w≠d.fst ∧ w≠d.snd ∧ (carrier d).val={d.fst,d.snd,w} := by
    have large : ({d.fst,d.snd} : Finset Nat).card<(carrier d).val.card := by
      rw [uniform _ (carrier d).property]
      exact (DistinctSupports.card_pair _ _).trans_lt (by decide)
    obtain ⟨w,hw,out⟩ := Finset.exists_mem_notMem_of_card_lt_card large
    have first : w≠d.fst := fun eq => out (by simp [eq])
    have second : w≠d.snd := fun eq => out (by simp [eq])
    refine ⟨w,hw,first,second,?_⟩
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v inTriple
      simp only [Finset.mem_insert,Finset.mem_singleton] at inTriple
      rcases inTriple with rfl | rfl | rfl
      · exact (Finset.mem_inter.mp (members d).1).1
      · exact (Finset.mem_inter.mp (members d).2).1
      · exact hw
    · have endpointsDiffer : d.fst≠d.snd := d.adj.ne
      simp [uniform _ (carrier d).property,Finset.card_insert_of_notMem,
        endpointsDiffer,first.symm,second.symm]
  let extra (d : G.Dart) : Nat := Classical.choose (third d)
  let gate (d : G.Dart) : Gate := (d.fst,d.snd,extra d)
  let ring := walk.darts.map gate
  let cut := (walk.darts.map fun d => (carrier d).val).toFinset
  have cutIn : cut⊆edges := by
    intro e he
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact (carrier d).property
  have dartLive : walk.darts≠[] := by
    intro empty
    have length := cyclic.three_le_length
    have count := walk.length_darts
    rw [empty,List.length_nil] at count
    omega
  have live : ring≠[] := fun empty => dartLive (List.map_eq_nil_iff.mp empty)
  have cutLive : cut.Nonempty := by
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil walk.darts dartLive
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem hd)⟩
  have lefts : inside ring = walk.darts.map (·.fst) := by simp [inside,ring,gate,left,List.map_map,Function.comp_def]
  have rights : ring.map right = walk.darts.map (·.snd) := by simp [ring,gate,right,List.map_map,Function.comp_def]
  have closes : ring.map right=(inside ring).drop 1++(inside ring).take 1 := by
    have together : inside ring ++ [z]=z::ring.map right := by
      rw [lefts,rights,walk.cons_map_snd_darts]
      exact walk.map_fst_darts_append
    cases path : inside ring with
    | nil =>
      have : ring.map left=[] := path
      exact (live (List.map_eq_nil_iff.mp this)).elim
    | cons head tail =>
      rw [path,List.cons_append,List.cons.injEq] at together
      simp [together.1,← together.2]
  have two {v : Nat} (hv : v∈inside ring) :
      ∃ d∈walk.darts, ∃ t∈walk.darts, d.fst=v ∧ t.snd=v ∧ carrier d≠carrier t := by
    have asEnd : v∈ring.map right := by
      rw [closes,List.mem_append,or_comm,← List.mem_append,List.take_append_drop]
      exact hv
    rw [lefts] at hv
    rw [rights] at asEnd
    obtain ⟨d,hd,starts⟩ := List.mem_map.mp hv
    obtain ⟨t,ht,ends⟩ := List.mem_map.mp asEnd
    refine ⟨d,hd,t,ht,starts,ends,distinct d t hd ht ?_⟩
    rintro rfl
    exact d.adj.ne (starts.trans ends.symm)
  have room : ∀ v∈inside ring, v∈domain := by
    intro v hv
    rw [lefts] at hv
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
    exact (Finset.mem_inter.mp (members d).1).2
  have exclusive {v : Nat} (hv : v∈inside ring) {e : Finset Nat} (he : e∈edges) (inEdge : v∈e) :
      e∈cut := by
    obtain ⟨d,hd,t,ht,first,last,different⟩ := two hv
    have cases := forced_edges bounded (room v hv)
      (first ▸ (Finset.mem_inter.mp (members d).1).1)
      (last ▸ (Finset.mem_inter.mp (members t).2).1) different he inEdge
    rcases cases with rfl | rfl
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem hd)
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)
  have layout : NeutralCycle.Shape ring := by
    refine ⟨live,by rw [lefts,walk.map_fst_darts]; exact cyclic.nodup_dropLast_support,closes,?_⟩
    intro w hw bad
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
    change extra s∈inside ring at bad
    have spare := Classical.choose_spec (third s)
    obtain ⟨d,hd,t,ht,first,last,different⟩ := two bad
    have cases := forced_edges bounded (room _ bad) (first ▸ (Finset.mem_inter.mp (members d).1).1)
      (last ▸ (Finset.mem_inter.mp (members t).2).1) different (carrier s).property spare.1
    rcases cases with equal | equal
    · have same : s=d := by
        by_contra notSame
        exact distinct s d hs hd notSame (Subtype.ext equal)
      exact spare.2.1 (first.symm.trans (congrArg (fun d : G.Dart => d.fst) same).symm)
    · have same : s=t := by
        by_contra notSame
        exact distinct s t hs ht notSame (Subtype.ext equal)
      exact spare.2.2.1 (last.symm.trans (congrArg (fun d : G.Dart => d.snd) same).symm)
  refine ⟨cut,cutIn,cutLive,?_⟩
  intro a
  obtain ⟨b,same,yes⟩ := NeutralCycle.exterior_extends layout a
  refine ⟨b,fun v off => same v (fun hv => off (room v hv)),?_,?_⟩
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have model : (NeutralCycle.gateRows (gate d)).eval b=true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (CNF.eval_eq_true_iff ..).mp yes r (List.mem_flatMap.mpr ⟨gate d,List.mem_map_of_mem hd,hr⟩)
    exact (Classical.choose_spec (third d)).2.2.2.symm ▸ mixed_of_eval model
  · intro e he v hv
    obtain ⟨orig,unused⟩ := Finset.mem_sdiff.mp he
    exact same v (fun hit => unused (exclusive hit orig hv))

theorem exterior_extension (edges : Hypergraph) (domain : Finset Nat) (a : Nat → Bool)
    (uniform : ThreeUniform edges) (room : ∀ e∈edges, 2≤(e∩domain).card)
    (bounded : UsesAtMostTwo edges domain) :
    ∃ b : Nat → Bool, (∀ v∉domain, b v=a v) ∧ Coloring edges b := by
  classical
  induction edges using Finset.strongInduction with
  | H edges ih =>
    have candidates (e : ↥edges) : Nonempty (PairIn e.val domain) := by
      obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (room e.val e.property)
      exact ⟨⟨x,y,hx,hy,diff⟩⟩
    let pick (e : ↥edges) := Classical.choice (candidates e)
    let G := pickedGraph pick
    by_cases acyclic : G.IsAcyclic
    · obtain ⟨color⟩ := acyclic.colorable_two
      let b (v : Nat) := if v∈domain then decide ((color v).val=1) else a v
      refine ⟨b,fun v off => by simp [b,off],?_⟩
      intro e he
      let p := pick ⟨e,he⟩
      have adj : G.Adj p.fst p.snd := ⟨⟨e,he⟩,.inl ⟨rfl,rfl⟩⟩
      have diff : color p.fst≠color p.snd := color.valid adj
      have hx := Finset.mem_inter.mp p.first
      have hy := Finset.mem_inter.mp p.second
      have unlike : b p.fst≠b p.snd := by
        intro same
        apply diff
        apply Fin.ext
        have fx := (color p.fst).isLt
        have fy := (color p.snd).isLt
        simp only [b,ite_eq_left hx.2,ite_eq_left hy.2,decide_eq_decide] at same
        omega
      cases h : b p.fst
      · exact ⟨p.snd,hy.1,p.fst,hx.1,Bool.eq_true_of_not_eq_false (fun no => unlike (h.trans no.symm)),h⟩
      · exact ⟨p.fst,hx.1,p.snd,hy.1,h,Bool.eq_false_of_not_eq_true (fun yes => unlike (h.trans yes.symm))⟩
    · obtain ⟨z,walk,cyclic⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp acyclic
      obtain ⟨cut,sub,live,extendsCut⟩ := cycle_slice uniform bounded pick walk cyclic
      have rest : edges\cut⊆edges := Finset.sdiff_subset
      have strict : edges\cut⊂edges := by
        apply Finset.ssubset_iff_subset_ne.mpr
        obtain ⟨e,he⟩ := live
        exact ⟨rest,fun eq => (Finset.mem_sdiff.mp (eq.symm ▸ sub he)).2 he⟩
      have smallBound : UsesAtMostTwo (edges\cut) domain := fun v hv =>
        (Finset.card_le_card (Finset.filter_subset_filter _ rest)).trans (bounded v hv)
      obtain ⟨base,agrees,model⟩ := ih (edges\cut) strict (fun e he => uniform e (rest he))
        (fun e he => room e (rest he)) smallBound
      obtain ⟨b,keeps,insideModel,elsewhere⟩ := extendsCut base
      refine ⟨b,fun v off => (keeps v off).trans (agrees v off),?_⟩
      intro e he
      by_cases on : e∈cut
      · exact insideModel e on
      · have stay : e∈edges\cut := Finset.mem_sdiff.mpr ⟨he,on⟩
        exact NAE.mixed_transfer (model e stay) (elsewhere e stay)

end CanonicalResidual.ProjectionWidth.RelativeBorder.TwiceInterior
