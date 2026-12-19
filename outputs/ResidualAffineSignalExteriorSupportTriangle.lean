import ResidualAffineSignalExteriorSupportColour
import ResidualProbeSharedSeedPairComponentsNative
import BinaryCoreBarrier

/-! On a binary exterior, positive pins are jointly feasible exactly when
their unary and pair tests pass. A triangle is therefore a feasible triple.
After deleting a vertex to obtain a bipartite graph, only triangles through
that vertex still need to be excluded. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names)
open BoundaryStates (Fits PairTests extendFromPairTests)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
  (adjacent vertices Bipartite coloring recognizes_bipartite layout_colors)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pivot (drop drop_iff pivot pivot_some pivot_none)
open BinaryFrameMonomials (center)

set_option maxRecDepth 7300
set_option maxHeartbeats 4200000

abbrev Edges := List Edge
abbrev Palette := Option Nat × Names

def ContainsTriangle (es : Edges) : Prop := ∃ x y z,x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    adjacent es x y = true ∧ adjacent es x z = true ∧ adjacent es y z = true

def Loopless (es : Edges) : Prop := ∀ e ∈ es,e.1 ≠ e.2

def Positive (f : CNF Nat) (xs : Names) : Prop := ∃ a : Nat → Bool,f.eval a = true ∧ ∀ x ∈ xs,a x = true

theorem adjacent_exact (es : Edges) (x y : Nat) : adjacent es x y = true ↔ (x,y) ∈ es ∨ (y,x) ∈ es := by
  simp [adjacent,Bool.or_eq_true]

theorem adjacent_swap (es : Edges) (x y : Nat) : adjacent es x y = adjacent es y x := by
  simp [adjacent,Bool.or_comm]

theorem edges_loopless (q : Boundary) : Loopless (edges q) := by
  rintro ⟨x,y⟩ found
  exact (mem_pairs.mp (List.mem_filter.mp found).1).2.2.ne

theorem adjacent_models {f : CNF Nat} {ns : Names} {x y : Nat} (thin : ProjectedPins.Binary f) :
    adjacent (edges (f,ns)) x y = true ↔ x ∈ ns ∧ y ∈ ns ∧ x ≠ y ∧
      ∃ a : Nat → Bool,f.eval a = true ∧ a x = true ∧ a y = true := by
  rw [adjacent_exact]
  constructor
  · rintro (first | second)
    · obtain ⟨hx,hy,h,a,valid,xt,yt⟩ := (mem_edges thin).mp first
      exact ⟨hx,hy,h.ne,a,valid,xt,yt⟩
    · obtain ⟨hy,hx,h,a,valid,yt,xt⟩ := (mem_edges thin).mp second
      exact ⟨hx,hy,h.ne.symm,a,valid,xt,yt⟩
  · rintro ⟨hx,hy,ne,a,valid,xt,yt⟩
    rcases lt_or_gt_of_ne ne with earlier | later
    · exact .inl ((mem_edges thin).mpr ⟨hx,hy,earlier,a,valid,xt,yt⟩)
    · exact .inr ((mem_edges thin).mpr ⟨hy,hx,later,a,valid,yt,xt⟩)

theorem positive_iff_pairs {f : CNF Nat} {ns xs : Names} (thin : ProjectedPins.Binary f) (inside : xs ⊆ ns) :
    Positive f xs ↔ f.Satisfiable ∧ (∀ x ∈ xs,Positive f [x]) ∧
      ∀ x ∈ xs,∀ y ∈ xs,x ≠ y → adjacent (edges (f,ns)) x y = true := by
  constructor
  · rintro ⟨a,valid,held⟩
    exact ⟨⟨a,valid⟩,fun x hx => ⟨a,valid,fun _ h => (List.mem_singleton.mp h).symm ▸ held x hx⟩,
      fun x hx y hy ne => (adjacent_models thin).mpr ⟨inside hx,inside hy,ne,a,valid,held x hx,held y hy⟩⟩
  · rintro ⟨⟨model,base⟩,single,pairsOK⟩
    let pins := xs.map fun x => (x,true)
    have tests : PairTests (fun a : Nat → Bool => f.eval a = true) pins := by
      intro check width included
      have shape {l : Nat × Bool} (used : l ∈ check) : l.1 ∈ xs ∧ l.2 = true := by
        obtain ⟨x,h,rfl⟩ := List.mem_map.mp (included l used)
        exact ⟨h,rfl⟩
      rcases check with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
      · exact ⟨model,base,fun _ used => (List.not_mem_nil used).elim⟩
      · obtain ⟨hx,value⟩ := shape List.mem_cons_self
        obtain ⟨a,valid,holds⟩ := single x.1 hx
        exact ⟨a,valid,fun l used => by
          obtain rfl := List.mem_singleton.mp used
          exact (holds _ List.mem_cons_self).trans value.symm⟩
      · obtain ⟨hx,xv⟩ := shape List.mem_cons_self
        obtain ⟨hy,yv⟩ := shape (List.mem_cons_of_mem _ List.mem_cons_self)
        have pair : ∃ a : Nat → Bool,f.eval a = true ∧ a x.1 = true ∧ a y.1 = true := by
          by_cases same : x.1 = y.1
          · obtain ⟨a,valid,holds⟩ := single x.1 hx
            exact ⟨a,valid,holds _ List.mem_cons_self,same ▸ holds _ List.mem_cons_self⟩
          · exact ((adjacent_models thin).mp (pairsOK x.1 hx y.1 hy same)).2.2.2
        obtain ⟨a,valid,xt,yt⟩ := pair
        refine ⟨a,valid,fun l used => ?_⟩
        rcases List.mem_cons.mp used with rfl | last
        · exact xt.trans xv.symm
        · obtain rfl := List.mem_singleton.mp last
          exact yt.trans yv.symm
      · simp at width
    obtain ⟨a,valid,all⟩ := extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority f thin) pins tests
    exact ⟨a,valid,fun v used => all (v,true) (List.mem_map_of_mem used)⟩

theorem triangle_iff_three_true {f : CNF Nat} {ns : Names} (thin : ProjectedPins.Binary f) :
    ContainsTriangle (edges (f,ns)) ↔ ∃ a : Nat → Bool,f.eval a = true ∧
      ∃ x y z,x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ∈ support ns a ∧ y ∈ support ns a ∧ z ∈ support ns a := by
  constructor
  · rintro ⟨x,y,z,nxy,nxz,nyz,xy,xz,yz⟩
    obtain ⟨hx,hy,_,a,ha,ax,ay⟩ := (adjacent_models thin).mp xy
    obtain ⟨_,hz,_,b,hb,bx,bz⟩ := (adjacent_models thin).mp xz
    obtain ⟨_,_,_,c,hc,cy,cz⟩ := (adjacent_models thin).mp yz
    let m := fun v => BoundaryStates.majority (a v) (b v) (c v)
    refine ⟨m,BinaryCoreSummary.widthTwo_majority f thin a b c ha hb hc,x,y,z,nxy,nxz,nyz,?_,?_,?_⟩
    · exact mem_support.mpr ⟨hx,BoundaryStates.majorityFirstSecond _ _ _ _ ax bx⟩
    · exact mem_support.mpr ⟨hy,BoundaryStates.majorityFirstThird _ _ _ _ ay cy⟩
    · exact mem_support.mpr ⟨hz,BoundaryStates.majoritySecondThird _ _ _ _ bz cz⟩
  · rintro ⟨a,valid,x,y,z,nxy,nxz,nyz,hx,hy,hz⟩
    have any {x y : Nat} (u : x ∈ support ns a) (v : y ∈ support ns a) (ne : x ≠ y) :
        adjacent (edges (f,ns)) x y = true :=
      (adjacent_models thin).mpr ⟨(mem_support.mp u).1,(mem_support.mp v).1,ne,a,valid,(mem_support.mp u).2,(mem_support.mp v).2⟩
    exact ⟨x,y,z,nxy,nxz,nyz,any hx hy nxy,any hx hz nxz,any hy hz nyz⟩

theorem no_triangle_iff_sparse {f : CNF Nat} {ns : Names} (thin : ProjectedPins.Binary f) (unique : ns.Nodup) :
    (¬ ContainsTriangle (edges (f,ns))) ↔ ∀ a : Nat → Bool,f.eval a = true → (support ns a).length ≤ 2 := by
  rw [triangle_iff_three_true thin]
  constructor
  · intro none a model
    rcases h : support ns a with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
    · decide
    · exact Nat.le_succ 1
    · exact Nat.le_refl 2
    · have d : (x::y::z::tail).Nodup := h ▸ unique.filter _
      have nxy : x ≠ y := fun eq => (List.nodup_cons.mp d).1 (eq ▸ List.mem_cons_self)
      have nxz : x ≠ z := fun eq => (List.nodup_cons.mp d).1 (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have nyz : y ≠ z := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp d).2).1 (eq ▸ List.mem_cons_self)
      exact (none ⟨a,model,x,y,z,nxy,nxz,nyz,h.symm ▸ List.mem_cons_self,
        h.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self,
        h.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩).elim
  · rintro sparse ⟨a,model,x,y,z,nxy,nxz,nyz,hx,hy,hz⟩
    have nd : [x,y,z].Nodup := by simp [nxy,nxz,nyz]
    have sub : [x,y,z] ⊆ support ns a := by
      intro t used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    have large := nd.length_le_of_subset sub
    have small := sparse a model
    simp only [List.length_cons,List.length_nil] at large
    omega

theorem triple_code_obstruction {q : Boundary} {x y z : Nat}
    (possible : ∀ s ∈ ([[x],[y],[z],[x,y],[x,z],[y,z],[x,y,z]] : List Names),
      ∃ a : Nat → Bool,q.1.eval a = true ∧ support q.2 a = s) :
    ¬ ∃ tag : Nat → Code,Detects q tag := by
  rintro ⟨tag,detects⟩
  have nonzero (s : Names) (listed : s ∈ ([[x],[y],[z],[x,y],[x,z],[y,z],[x,y,z]] : List Names)) (live : s ≠ []) :
      aggregate tag s ≠ (false,false) := by
    obtain ⟨a,valid,same⟩ := possible s listed
    rw [← same]
    exact (detects a valid).mpr (same.symm ▸ live)
  have single (u : Nat) (used : [u] ∈ ([[x],[y],[z],[x,y],[x,z],[y,z],[x,y,z]] : List Names)) :
      tag u ≠ (false,false) := by simpa [aggregate] using nonzero [u] used (by simp)
  have sep (u v : Nat) (used : [u,v] ∈ ([[x],[y],[z],[x,y],[x,z],[y,z],[x,y,z]] : List Names)) : tag u ≠ tag v := by
    intro same
    have bad := nonzero [u,v] used (by simp)
    apply bad
    simp [aggregate,same,Bool.zero_eq_false,Bool.add_eq_xor]
  have ax := single x (by simp)
  have ay := single y (by simp)
  have az := single z (by simp)
  have xy := sep x y (by simp)
  have xz := sep x z (by simp)
  have yz := sep y z (by simp)
  have collapse (a b c : Code) (ha : a ≠ (false,false)) (hb : b ≠ (false,false)) (hc : c ≠ (false,false))
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      (a.1 + (b.1 + c.1),a.2 + (b.2 + c.2)) = (false,false) := by
    rcases a with ⟨a₁,a₂⟩
    rcases b with ⟨b₁,b₂⟩
    rcases c with ⟨c₁,c₂⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
      simp_all [Bool.add_eq_xor]
  exact nonzero [x,y,z] (by simp) (by simp)
    (by simpa [aggregate] using collapse (tag x) (tag y) (tag z) ax ay az xy xz yz)

theorem bipartite_triangle_free {es : Edges} (proper : Bipartite es) : ¬ ContainsTriangle es := by
  obtain ⟨a,valid⟩ := proper
  rintro ⟨x,y,z,_,_,_,xy,xz,yz⟩
  have sep {u v : Nat} (seen : adjacent es u v = true) : a u ≠ a v :=
    ((adjacent_exact es u v).mp seen).elim (valid _) (fun used => (valid _ used).symm)
  have impossible (u v w : Bool) : ¬ (u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
    cases u <;> cases v <;> cases w <;> decide
  exact impossible _ _ _ ⟨sep xy,sep xz,sep yz⟩

def apexTriangle (q : Edges × Nat) : Bool :=
  (drop q.1 [q.2]).any fun e => adjacent q.1 q.2 e.1 && adjacent q.1 q.2 e.2

theorem apexTriangle_iff {es : Edges} {v : Nat} (works : Bipartite (drop es [v])) :
    apexTriangle (es,v) = true ↔ ContainsTriangle es := by
  constructor
  · intro yes
    obtain ⟨⟨x,y⟩,used,checks⟩ := List.any_eq_true.mp yes
    obtain ⟨he,hx,hy⟩ := drop_iff.mp used
    obtain ⟨vx,vy⟩ := Bool.and_eq_true_iff.mp checks
    have xy : x ≠ y := by
      obtain ⟨a,proper⟩ := works
      intro same
      exact proper (x,y) used (congrArg a same)
    exact ⟨v,x,y,fun eq => hx (List.mem_singleton.mpr eq.symm),fun eq => hy (List.mem_singleton.mpr eq.symm),
      xy,vx,vy,(adjacent_exact es x y).mpr (.inl he)⟩
  · rintro ⟨x,y,z,xy,xz,yz,hxy,hxz,hyz⟩
    have applyEdge {u w : Nat} (notU : u ≠ v) (notW : w ≠ v) (uw : adjacent es u w = true)
        (vu : adjacent es v u = true) (vw : adjacent es v w = true) : apexTriangle (es,v) = true := by
      apply List.any_eq_true.mpr
      rcases (adjacent_exact es u w).mp uw with fwd | bwd
      · exact ⟨(u,w),drop_iff.mpr ⟨fwd,by simpa,by simpa⟩,Bool.and_eq_true_iff.mpr ⟨vu,vw⟩⟩
      · exact ⟨(w,u),drop_iff.mpr ⟨bwd,by simpa,by simpa⟩,Bool.and_eq_true_iff.mpr ⟨vw,vu⟩⟩
    by_cases xV : x = v
    · subst v
      exact applyEdge xy.symm xz.symm hyz hxy hxz
    by_cases yV : y = v
    · subst v
      exact applyEdge xy yz.symm hxz (by rwa [adjacent_swap]) hyz
    by_cases zV : z = v
    · subst v
      exact applyEdge xz yz hxy (by rwa [adjacent_swap]) (by rwa [adjacent_swap])
    have stays {u w : Nat} (nu : u ≠ v) (nw : w ≠ v) (hit : adjacent es u w = true) :
        adjacent (drop es [v]) u w = true := by
      apply (adjacent_exact _ _ _).mpr
      exact ((adjacent_exact _ _ _).mp hit).imp
        (fun e => drop_iff.mpr ⟨e,by simpa,by simpa⟩) (fun e => drop_iff.mpr ⟨e,by simpa,by simpa⟩)
    exact (bipartite_triangle_free works ⟨x,y,z,xy,xz,yz,stays xV yV hxy,stays xV zV hxz,stays yV zV hyz⟩).elim

def code (p : Palette) (v : Nat) : Code := if p.1 == some v then (true,true) else bitCode p.2 v

def fromPivot (q : Edges × Nat) : Option Palette :=
  if apexTriangle q then none else some (some q.2,center (coloring (drop q.1 [q.2])))

def paint (es : Edges) : Option Palette :=
  let f := coloring es
  if TwoSAT.solve f then some (none,center f) else (pivot es).bind fun v => fromPivot (es,v)

def NearBipartite (es : Edges) : Prop := Bipartite es ∨ ∃ v ∈ vertices es,Bipartite (drop es [v])

theorem paint_iff (es : Edges) : (paint es).isSome = true ↔ ¬ ContainsTriangle es ∧ NearBipartite es := by
  by_cases base : TwoSAT.solve (coloring es) = true
  · have bi := (recognizes_bipartite _).mp base
    simp [paint,base,bipartite_triangle_free bi,NearBipartite,bi]
  · have noBi : ¬ Bipartite es := fun yes => base ((recognizes_bipartite _).mpr yes)
    cases picked : pivot es with
    | none =>
      have impossible : ¬ NearBipartite es := fun h => h.elim noBi (fun ⟨v,used,yes⟩ => (pivot_none.mp picked) v used yes)
      simp [paint,base,picked,impossible]
    | some v =>
      obtain ⟨used,bi⟩ := pivot_some picked
      have near : NearBipartite es := .inr ⟨v,used,bi⟩
      by_cases loop : apexTriangle (es,v) = true
      · have yes := (apexTriangle_iff bi).mp loop
        simp [paint,base,picked,fromPivot,loop,yes]
      · have no : ¬ ContainsTriangle es := fun yes => loop ((apexTriangle_iff bi).mpr yes)
        simp [paint,base,picked,fromPivot,loop,no,near]

theorem code_nonzero (p : Palette) (v : Nat) : code p v ≠ (false,false) := by
  unfold code
  split
  · decide
  · unfold bitCode
    cases p.2.contains v <;> decide

private theorem code_at {v x : Nat} {side : Names} (same : v = x) : code (some v,side) x = (true,true) := by
  subst x
  simp [code]

private theorem code_else {v x : Nat} {side : Names} (ne : v ≠ x) : code (some v,side) x = bitCode side x := by
  have other : ((some v : Option Nat) == some x) = false :=
    Bool.eq_false_iff.mpr (fun yes => ne (Option.some.inj (beq_iff_eq.mp yes)))
  simp only [code,other,Bool.false_eq_true,ite_false]

private theorem code_not_both (side : Names) (v : Nat) : bitCode side v ≠ (true,true) := by
  unfold bitCode
  cases side.contains v <;> decide

theorem paint_colours {es : Edges} {p : Palette} (simple : Loopless es) (found : paint es = some p) :
    ∀ e ∈ es,code p e.1 ≠ code p e.2 := by
  dsimp only [paint] at found
  split at found
  · rename_i accepted
    have same : (none,center (coloring es)) = p := Option.some.inj found
    subst p
    intro e used equal
    have differs := layout_colors accepted e used
    exact differs (congrArg Prod.snd equal)
  · obtain ⟨v,picked,chosen⟩ := Option.bind_eq_some_iff.mp found
    unfold fromPivot at chosen
    split at chosen
    · contradiction
    · have same : (some v,center (coloring (drop es [v]))) = p := Option.some.inj chosen
      subst p
      have ok := (recognizes_bipartite _).mpr (pivot_some picked).2
      intro e used equal
      by_cases first : v = e.1
      · have notSecond : v ≠ e.2 := fun eq => simple e used (first.symm.trans eq)
        rw [code_at first,code_else notSecond] at equal
        exact (code_not_both _ _ equal.symm).elim
      · by_cases second : v = e.2
        · rw [code_else first,code_at second] at equal
          exact (code_not_both _ _ equal).elim
        · have old : e ∈ drop es [v] := drop_iff.mpr
            ⟨used,fun h => first (List.mem_singleton.mp h).symm,fun h => second (List.mem_singleton.mp h).symm⟩
          have differs := layout_colors ok e old
          apply differs
          rw [code_else first,code_else second] at equal
          exact congrArg Prod.snd equal

theorem paint_detects {f : CNF Nat} {ns : Names} {p : Palette} (thin : ProjectedPins.Binary f)
    (distinct : ns.Nodup) (found : paint (edges (f,ns)) = some p) : Detects (f,ns) (code p) := by
  have yes : (paint (edges (f,ns))).isSome = true := by simp only [found,Option.isSome_some]
  have guard := ((paint_iff (edges (f,ns))).mp yes).1
  exact colour_detects thin distinct ((no_triangle_iff_sparse thin distinct).mp guard)
    ⟨fun v _ => code_nonzero _ v,paint_colours (edges_loopless _) found⟩

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Triangle
