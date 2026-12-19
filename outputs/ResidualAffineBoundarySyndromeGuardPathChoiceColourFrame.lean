import ResidualAffineBoundarySyndromeGuardPathChoiceCoherentReplay
import ResidualWideRelativeObservedColourReports
import ResidualColourDegreeAttachmentHardness

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility (Board Vertex Endpoint Model prepare liveRows live_exact allowed allowed_exact)
open PairCompatibility.ObservedColour (Color key key_eq exterior outside_data outside_used outside_thin forbid)
open ColourApexFold (Graph adjacent adjacent_iff adjacent_symm Colourable Proper ShortCycleFree)
open ColourApexFold.SquareParityPadding (Loopless)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1450000
set_option maxRecDepth 4300

abbrev Site := Nat × Nat

def sites (g : Graph) : List Site := g.1.dedup.zipIdx

def lit (v : Nat) (c : Color) : Literal Nat := (key v c,true)

def row (v : Nat) : Clause Nat := (List.finRange 3).map (lit v)

def menu (v : Nat) : CompatibilityClosure.Domain := (row v).map (fun l => [l])

def vertex (x : Site) : Vertex := (x.2,menu x.1)

def offer (x : Site) (c : Color) : Endpoint := (x.2,[lit x.1 c])

def rows (g : Graph) : CNF Nat := g.1.dedup.map row

def raw (g : Graph) : CNF Nat := exterior g ++ rows g

def board (g : Graph) : Board := prepare (build (exterior g)) (ChoiceFusion.singletonMenus (rows g))

theorem board_sites (g : Graph) : (board g).1 = (sites g).map vertex := by
  have eq : ChoiceFusion.singletonMenus (rows g) = g.1.dedup.map menu := by
    simp only [ChoiceFusion.singletonMenus,rows,List.map_map,Function.comp_def]
    rfl
  change PairCompatibility.vertices (ChoiceFusion.singletonMenus (rows g)) = _
  simp only [eq,PairCompatibility.vertices,List.zipIdx_map,List.map_map,sites,Function.comp_def]
  rfl

theorem offer_list (x : Site) : (vertex x).2 = (List.finRange 3).map (fun c => (offer x c).2) := by
  simp only [vertex,menu,row,offer,List.map_map,Function.comp_def]

theorem offer_spec {x : Site} {p : Clause Nat} :
    p ∈ (vertex x).2 ↔ ∃ c : Color,p = (offer x c).2 := by
  rw [offer_list]
  constructor
  · rintro h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    exact List.mem_map_of_mem (List.mem_finRange c)

theorem site_name {g : Graph} {x : Site} (hx : x ∈ sites g) : x.1 ∈ g.1 :=
  List.mem_dedup.mp (List.fst_mem_of_mem_zipIdx hx)

theorem site_for_name {g : Graph} {x : Nat} (hx : x ∈ g.1) : ∃ s ∈ sites g,s.1 = x := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp (List.mem_dedup.mpr hx)
  exact ⟨(x,i),List.mk_mem_zipIdx_iff_getElem?.mpr h,rfl⟩

theorem site_for_id {g : Graph} {x y : Site} (hx : x ∈ sites g) (hy : y ∈ sites g)
    (h : x.2 = y.2) : x = y := by
  have hx' := List.mem_zipIdx_iff_getElem?.mp hx
  have hy' := List.mem_zipIdx_iff_getElem?.mp hy
  rw [h,hy'] at hx'
  exact Prod.ext (Option.some.inj hx').symm h

theorem vertex_mem {g : Graph} {x : Site} (hx : x ∈ sites g) : vertex x ∈ (board g).1 := by
  rw [board_sites]
  exact List.mem_map_of_mem hx

theorem endpoint_mem {g : Graph} {x : Site} (hx : x ∈ sites g) (c : Color) :
    offer x c ∈ PairCompatibility.endpoints (board g).1 := by
  exact List.mem_flatMap.mpr ⟨vertex x,vertex_mem hx,List.mem_map_of_mem (offer_spec.mpr ⟨c,rfl⟩)⟩

theorem exterior_negative (g : Graph) : ∀ r ∈ exterior g, ChoiceCoherent.Replay.negative r = true := by
  intro r hr
  obtain ⟨⟨u,v⟩,_,c,rfl⟩ := outside_data hr
  rfl

theorem rows_width (g : Graph) : ∀ r ∈ rows g,r.length = 3 := by
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  simp [row]

theorem raw_width (g : Graph) : ∀ r ∈ raw g,r.length ≤ 3 := by
  intro r hr
  exact (List.mem_append.mp hr).elim (fun thin => (outside_thin g r thin).trans (by decide))
    (fun wide => (rows_width g r wide).le)

theorem raw_parts (g : Graph) : OneMiddle.binaryPart (raw g) = exterior g ∧ OneMiddle.widePart (raw g) = rows g := by
  constructor
  · rw [OneMiddle.binaryPart,raw,List.filter_append]
    have left : (exterior g).filter OneMiddle.narrow = exterior g :=
      List.filter_eq_self.mpr (fun r hr => decide_eq_true (outside_thin g r hr))
    have right : (rows g).filter OneMiddle.narrow = [] :=
      List.filter_eq_nil_iff.mpr (fun r hr => by simp [OneMiddle.narrow,rows_width g r hr])
    simp only [left,right,List.append_nil]
  · rw [OneMiddle.widePart,raw,List.filter_append]
    have left : (exterior g).filter (fun r => !OneMiddle.narrow r) = [] :=
      List.filter_eq_nil_iff.mpr (fun r hr => by simp [OneMiddle.narrow,outside_thin g r hr])
    have right : (rows g).filter (fun r => !OneMiddle.narrow r) = rows g :=
      List.filter_eq_self.mpr (fun r hr => by simp [OneMiddle.narrow,rows_width g r hr])
    simp only [left,right,List.nil_append]

theorem binary_live (g : Graph) : checkPins (build (exterior g)) [] = true := by
  rw [ChoiceCoherent.Replay.negative_check (exterior_negative g) (by simp)]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨u,v⟩,_,c,rfl⟩ := outside_data hr
  rfl

theorem pins_pair {g : Graph} (free : Loopless g) (u v : Nat) (c d : Color) :
    checkPins (build (exterior g)) [lit u c,lit v d] = true ↔ adjacent g u v = false ∨ c ≠ d := by
  rw [ChoiceCoherent.Replay.negative_check (exterior_negative g)]
  · constructor
    · intro fit
      by_cases same : c = d
      · subst d
        apply Or.inl (Bool.eq_false_iff.mpr ?_)
        intro edge
        rcases adjacent_iff.mp edge with one | two
        · have check := (CNF.eval_eq_true_iff ..).mp fit _ (outside_used one c)
          simp [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,ChoiceCoherent.Replay.assignment,lit,
            Clause.eval_cons,Clause.eval_nil,Literal.eval] at check
        · have check := (CNF.eval_eq_true_iff ..).mp fit _ (outside_used two c)
          simp [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow,ChoiceCoherent.Replay.assignment,lit,
            Clause.eval_cons,Clause.eval_nil,Literal.eval] at check
      · exact Or.inr same
    · intro usable
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨⟨x,y⟩,he,i,rfl⟩ := outside_data hr
      have neq : x ≠ y := free _ he
      have eval (k : Nat) :
          ChoiceCoherent.Replay.assignment [lit u c,lit v d] (key k i) = true ↔
            (k = u ∧ i = c) ∨ (k = v ∧ i = d) := by
        simp [ChoiceCoherent.Replay.assignment,lit,Prod.mk.injEq,key_eq]
      have cannot (both : ChoiceCoherent.Replay.assignment [lit u c,lit v d] (key x i) = true ∧
          ChoiceCoherent.Replay.assignment [lit u c,lit v d] (key y i) = true) : False := by
        have xFits := (eval x).mp both.1
        have yFits := (eval y).mp both.2
        have between (edge : adjacent g u v = true) (co : c = d) : False :=
          usable.elim (fun no => Bool.false_ne_true (no.symm.trans edge)) (fun ne => ne co)
        rcases xFits with ⟨xu,ic⟩ | ⟨xv,id⟩ <;> rcases yFits with ⟨yu,jc⟩ | ⟨yv,jd⟩
        · exact neq (xu.trans yu.symm)
        · exact between (adjacent_iff.mpr (Or.inl (by simpa only [xu,yv] using he))) (ic.symm.trans jd)
        · exact between (adjacent_iff.mpr (Or.inr (by simpa only [xv,yu] using he))) (jc.symm.trans id)
        · exact neq (xv.trans yv.symm)
      by_cases xOn : ChoiceCoherent.Replay.assignment [lit u c,lit v d] (key x i) = true
      · have off := Bool.eq_false_iff.mpr (fun yOn => cannot ⟨xOn,yOn⟩)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(key y i,false),by simp [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow],off⟩
      · have off := Bool.eq_false_iff.mpr xOn
        exact (Clause.eval_eq_true_iff ..).mpr ⟨(key x i,false),by simp [forbid,RelativePositiveBoundary.Barrier.ReadyImage.mutexRow],off⟩
  · intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl <;> rfl

theorem allowed_colours {g : Graph} (free : Loopless g) {x y : Site}
    (hx : x ∈ sites g) (hy : y ∈ sites g) (c d : Color) :
    allowed (board g) (offer x c) (offer y d) = true ↔ adjacent g x.1 y.1 = false ∨ c ≠ d := by
  constructor
  · intro h
    have good := ((PairCompatibility.prepare_pair.mp ((allowed_exact ..).mp h).1).2.2)
    exact (pins_pair free x.1 y.1 c d).mp good
  · intro h
    have front := (pins_pair free x.1 y.1 c d).mpr h
    have back := (pins_pair free y.1 x.1 d c).mpr (h.elim
      (fun no => Or.inl ((adjacent_symm _ _ _).trans no)) (fun ne => Or.inr ne.symm))
    exact (allowed_exact ..).mpr
      ⟨PairCompatibility.prepare_pair.mpr ⟨endpoint_mem hx c,endpoint_mem hy d,front⟩,
       PairCompatibility.prepare_pair.mpr ⟨endpoint_mem hy d,endpoint_mem hx c,back⟩⟩

theorem no_loop {g : Graph} (free : Loopless g) (x : Nat) : adjacent g x x = false := by
  apply Bool.eq_false_iff.mpr
  intro test
  have loop := (adjacent_iff.mp test).elim id id
  exact free _ loop rfl

theorem live_colour {g : Graph} (free : Loopless g) {x : Site} (hx : x ∈ sites g) (c : Color) :
    (offer x c).2 ∈ liveRows (board g) (vertex x) :=
  live_exact.mpr ⟨offer_spec.mpr ⟨c,rfl⟩,(allowed_colours free hx hx _ _).mpr (Or.inl (no_loop free x.1))⟩

theorem model_exact {g : Graph} (free : Loopless g) : Model (board g) ↔ Colourable g 3 := by
  classical
  constructor
  · rintro ⟨pick,loc,edges⟩
    have found (x : Nat) (hx : x ∈ g.1) : ∃ s ∈ sites g,∃ c : Color, s.1 = x ∧ pick s.2 = (offer s c).2 := by
      obtain ⟨s,hs,read⟩ := site_for_name hx
      obtain ⟨c,hit⟩ := offer_spec.mp (loc (vertex s) (vertex_mem hs))
      exact ⟨s,hs,c,read,hit⟩
    let witness (x : Nat) : Site × Color := if hx : x ∈ g.1 then
      (Classical.choose (found x hx),Classical.choose (Classical.choose_spec (found x hx)).2) else ((0,0),0)
    have picks (x : Nat) (hx : x ∈ g.1) : (witness x).1 ∈ sites g ∧ (witness x).1.1 = x ∧
        pick (witness x).1.2 = (offer (witness x).1 (witness x).2).2 := by
      have h := Classical.choose_spec (found x hx)
      simpa only [witness,dite_eq_left hx] using
        And.intro h.1 (Classical.choose_spec h.2)
    refine ⟨fun x => (witness x).2,fun x hx y hy adjacentXY => ?_⟩
    obtain ⟨sx,xname,xpick⟩ := picks x hx
    obtain ⟨sy,yname,ypick⟩ := picks y hy
    have a := edges (vertex (witness x).1) (vertex_mem sx) (vertex (witness y).1) (vertex_mem sy)
    have b := edges (vertex (witness y).1) (vertex_mem sy) (vertex (witness x).1) (vertex_mem sx)
    simp only [vertex,xpick,ypick,offer] at a b
    have comp := (allowed_colours free sx sy (witness x).2 (witness y).2).mp ((allowed_exact ..).mpr ⟨a,b⟩)
    exact comp.resolve_left (by simp [xname,yname,adjacentXY])
  · rintro ⟨paint,proper⟩
    let pick (i : Nat) := match (g.1.dedup)[i]? with
      | none => []
      | some x => [lit x (paint x)]
    have lookup (s : Site) (hs : s ∈ sites g) : pick s.2 = (offer s (paint s.1)).2 := by
      change (match (g.1.dedup)[s.2]? with | none => [] | some x => [lit x (paint x)]) = _
      rw [List.mem_zipIdx_iff_getElem?.mp hs]
      rfl
    refine ⟨pick,?_,?_⟩
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (board_sites g ▸ hv)
      exact offer_spec.mpr ⟨paint x.1,lookup x hx⟩
    · intro u hu v hv
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (board_sites g ▸ hu)
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (board_sites g ▸ hv)
      have comp : allowed (board g) (offer x (paint x.1)) (offer y (paint y.1)) = true := by
        apply (allowed_colours free hx hy _ _).mpr
        cases edge : adjacent g x.1 y.1
        · exact Or.inl rfl
        · exact Or.inr (proper x.1 (site_name hx) y.1 (site_name hy) edge)
      simpa only [vertex,offer,lookup x hx,lookup y hy] using ((allowed_exact ..).mp comp).1

theorem raw_exact {g : Graph} (free : Loopless g) : (raw g).Satisfiable ↔ Colourable g 3 := by
  have plain : (raw g).Satisfiable ↔ ChoiceDominance.Model (exterior g) (rows g) := by
    simp [raw,CNF.Satisfiable,CNF.eval_append,Bool.and_eq_true,ChoiceDominance.Model]
  exact plain.trans ((ChoiceFusion.singletonMenus_exact (outside_thin g)).symm.trans
    ((PairCompatibility.prepare_exact (binary_live g) _).symm.trans (model_exact free)))

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
