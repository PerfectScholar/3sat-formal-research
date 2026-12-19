import ResidualBorrowedCoverObstructions
import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominanceOneOmissionConflictKernelRealizationBudgetHardness

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions.Budget

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ChainMatching.Resources (option_index table_compatible)
open scoped List

set_option maxRecDepth 19000
set_option maxHeartbeats 1300000

def baseKey (v : Nat) : Nat := 2*v

def guardKey (i : Nat) : Nat := 2*i+1

def keys (g : Cslib.Complexity.Graph) : List Nat :=
  (g.vertices.dedup.map baseKey) ++ ((List.range (g.vertices.length+1)).map guardKey)

def headName (a : Nat) : Nat := 3*a

def demand (a : Nat) : Clause' := [(headName a,true),(headName a+1,true),(headName a+2,true)]

def denial (a b : Nat) : Clause' := [(headName a,false),(headName b,false)]

def originalEdge (es : List (Nat × Nat)) (a b : Nat) : Bool :=
  (a%2 == 0 && b%2 == 0) && (es.contains (a/2,b/2) || es.contains (b/2,a/2))

def forbidden (es : List (Nat × Nat)) (a b : Nat) : Bool :=
  (a != b) && !originalEdge es a b

def denials (g : Cslib.Complexity.Graph) : Rows :=
  (keys g).flatMap fun a => ((keys g).filter (forbidden g.edges a)).map (denial a)

def instanceRows (g : Cslib.Complexity.Graph) : Rows := (keys g).map demand ++ denials g

abbrev RepairInput := Rows × Nat

def retained (f : Rows) (removed : List Nat) : List Pick :=
  (pool f).filter fun x => !removed.contains x.2.1

def Repairs (f : Rows) (removed : List Nat) : Prop :=
  ∃ color, ChoiceMatching.Scheme (collisions f) (retained f removed) color

def RepairWithin : Set RepairInput :=
  {p | ∃ removed : List Nat, removed.length ≤ p.2 ∧ Repairs p.1 removed}

private theorem key_base_inj : Function.Injective baseKey := by
  intro a b eq
  simp only [baseKey] at eq
  omega

private theorem key_guard_inj : Function.Injective guardKey := by
  intro a b eq
  simp only [guardKey] at eq
  omega

private theorem head_inj : Function.Injective headName := by
  intro a b eq
  simp only [headName] at eq
  omega

private theorem keys_nodup (g : Cslib.Complexity.Graph) : (keys g).Nodup := by
  rw [keys,List.nodup_append]
  refine ⟨(List.nodup_dedup _).map key_base_inj,(List.nodup_range).map key_guard_inj,?_⟩
  intro a av b aw same
  subst b
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp av
  obtain ⟨i,_,eq⟩ := List.mem_map.mp aw
  simp only [baseKey,guardKey] at eq
  omega

private theorem base_in_keys {g : Cslib.Complexity.Graph} {v : Nat} (hv : v ∈ g.vertices) : baseKey v ∈ keys g :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_dedup.mpr hv))

private theorem guard_in_keys {g : Cslib.Complexity.Graph} {i : Nat} (hi : i < g.vertices.length+1) : guardKey i ∈ keys g :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))

private theorem source_edge_iff {g : Cslib.Complexity.Graph} {u v : Nat} (apart : u ≠ v) :
    originalEdge g.edges (baseKey u) (baseKey v) = true ↔ g.toSimpleGraph.Adj u v := by
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp [originalEdge,baseKey,apart,Bool.or_eq_true]

private theorem original_edge_base {g : Cslib.Complexity.Graph} {a b : Nat}
    (ha : a ∈ keys g) (hb : b ∈ keys g) (edge : originalEdge g.edges a b = true) :
    ∃ u ∈ g.vertices, ∃ v ∈ g.vertices, a = baseKey u ∧ b = baseKey v := by
  have bit := (Bool.and_eq_true_iff.mp edge).1
  have a0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp bit).1
  have b0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp bit).2
  have decode {k : Nat} (seen : k ∈ keys g) (even : k%2 = 0) : ∃ u ∈ g.vertices,k = baseKey u := by
    rcases List.mem_append.mp seen with own | guards
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp own
      exact ⟨u,List.mem_dedup.mp hu,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp guards
      simp [guardKey] at even
  obtain ⟨u,hu,eqU⟩ := decode ha a0
  obtain ⟨v,hv,eqV⟩ := decode hb b0
  exact ⟨u,hu,v,hv,eqU,eqV⟩

private theorem forbidden_symm (g : Cslib.Complexity.Graph) (a b : Nat) :
    forbidden g.edges a b = forbidden g.edges b a := by
  have neq : (a != b) = (b != a) := Bool.eq_iff_iff.mpr (by simp [bne_iff_ne,ne_comm])
  unfold forbidden originalEdge
  rw [neq]
  rw [Bool.and_comm (a%2 == 0) (b%2 == 0),Bool.or_comm (g.edges.contains (a/2,b/2)) (g.edges.contains (b/2,a/2))]

private theorem denial_shape {g : Cslib.Complexity.Graph} {r : Clause'} :
    r ∈ denials g ↔ ∃ a ∈ keys g, ∃ b ∈ keys g, forbidden g.edges a b = true ∧ r = denial a b := by
  simp only [denials,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨a,ha,b,⟨hb,h⟩,rfl⟩
    exact ⟨a,ha,b,hb,h,rfl⟩
  · rintro ⟨a,ha,b,hb,h,rfl⟩
    exact ⟨a,ha,b,⟨hb,h⟩,rfl⟩

private theorem negative_denial {g : Cslib.Complexity.Graph} {r : Clause'} (hr : r ∈ denials g) :
    ChainMatching.Resources.negativePair r = true := by
  obtain ⟨a,_,b,_,h,rfl⟩ := denial_shape.mp hr
  have apart := bne_iff_ne.mp (Bool.and_eq_true_iff.mp h).1
  exact bne_iff_ne.mpr (fun eq => apart (head_inj eq))

private theorem collision_rows (g : Cslib.Complexity.Graph) : collisions (instanceRows g) = denials g := by
  unfold collisions ChainMatching.Resources.collisionTable instanceRows
  rw [List.filter_append]
  have clean : ((keys g).map demand).filter ChainMatching.Resources.negativePair = [] := by
    simp [List.filter_map,demand,ChainMatching.Resources.negativePair]
  rw [clean,List.nil_append,List.filter_eq_self.mpr (fun _ => negative_denial)]

private theorem positive_rows (g : Cslib.Complexity.Graph) : groups (instanceRows g) = (keys g).map demand := by
  unfold groups instanceRows
  rw [List.filter_append]
  have yes : ((keys g).map demand).filter positiveRow = (keys g).map demand := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    rfl
  have no : (denials g).filter positiveRow = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨a,_,b,_,_,rfl⟩ := denial_shape.mp hr
    change ¬ false = true
    simp
  rw [yes,no,List.append_nil]

private theorem pick_shape {g : Cslib.Complexity.Graph} {x : Pick} :
    x ∈ pool (instanceRows g) ↔ ∃ hi : x.1 < (keys g).length,
      ∃ j < 3, x.2 = (headName (keys g)[x.1]+j,true) := by
  rw [pool,domains,option_index,positive_rows]
  constructor
  · rintro ⟨hi,used⟩
    have small : x.1 < (keys g).length := by simpa using hi
    have h : x.2 ∈ demand (keys g)[x.1] := by simpa only [List.getElem_map] using used
    refine ⟨small,?_⟩
    rcases List.mem_cons.mp h with eq | rest
    · exact ⟨0,by decide,by simpa using eq⟩
    rcases List.mem_cons.mp rest with eq | rest
    · exact ⟨1,by decide,eq⟩
    · exact ⟨2,by decide,List.mem_singleton.mp rest⟩
  · rintro ⟨hi,j,bound,eq⟩
    have small : x.1 < ((keys g).map demand).length := by simpa using hi
    refine ⟨small,?_⟩
    rw [List.getElem_map,eq]
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl <;> simp [demand]

private theorem forbidden_as_clash {g : Cslib.Complexity.Graph} {a b i j : Nat}
    (ha : a ∈ keys g) (hb : b ∈ keys g) (hi : i < 3) (hj : j < 3) :
    clash (collisions (instanceRows g)) (headName a+i) (headName b+j) = true ↔
      i = 0 ∧ j = 0 ∧ forbidden g.edges a b = true := by
  rw [collision_rows,clash,Bool.or_eq_true_iff]
  constructor
  · rintro (hit | hit)
    · obtain ⟨u,_,v,_,used,eq⟩ := denial_shape.mp (List.contains_iff_mem.mp hit)
      simp only [denial,List.cons.injEq,Prod.mk.injEq,and_true,headName] at eq
      obtain ⟨sameA,sameB⟩ : a = u ∧ b = v := by omega
      have zeroA : i = 0 := by omega
      have zeroB : j = 0 := by omega
      exact ⟨zeroA,zeroB,by simpa [sameA,sameB] using used⟩
    · obtain ⟨u,_,v,_,used,eq⟩ := denial_shape.mp (List.contains_iff_mem.mp hit)
      simp only [denial,List.cons.injEq,Prod.mk.injEq,and_true,headName] at eq
      obtain ⟨sameA,sameB⟩ : b = u ∧ a = v := by omega
      have zeroA : i = 0 := by omega
      have zeroB : j = 0 := by omega
      exact ⟨zeroA,zeroB,by simpa [sameA,sameB,forbidden_symm g v u] using used⟩
  · rintro ⟨rfl,rfl,used⟩
    exact Or.inl (List.contains_iff_mem.mpr (denial_shape.mpr ⟨a,ha,b,hb,used,rfl⟩))

private theorem keep_iff {f : Rows} {removed : List Nat} {d : Pick} :
    d ∈ retained f removed ↔ d ∈ pool f ∧ d.2.1 ∉ removed := by
  simp [retained,List.mem_filter]

private theorem choice_at {g : Cslib.Complexity.Graph} {a : Nat} (ha : a ∈ keys g) :
    ∃ x ∈ pool (instanceRows g), ∃ hx : x.1 < (keys g).length,
      (keys g)[x.1] = a ∧ x.2 = (headName a,true) := by
  obtain ⟨idx,hi,eq⟩ := List.mem_iff_getElem.mp ha
  refine ⟨(idx,headName a,true),pick_shape.mpr ⟨hi,0,by decide,?_⟩,hi,eq,rfl⟩
  exact Prod.ext (by rw [Nat.add_zero,eq]) rfl

private theorem color_decodes_clash {g : Cslib.Complexity.Graph} {removed : List Nat} {color : Pick → Pick}
    (shape : ChoiceMatching.Scheme (collisions (instanceRows g)) (retained (instanceRows g) removed) color)
    {x y : Pick} (hx : x ∈ retained (instanceRows g) removed) (hy : y ∈ retained (instanceRows g) removed)
    (apart : x.1 ≠ y.1) (px : x.2.2 = true) (py : y.2.2 = true) :
    clash (collisions (instanceRows g)) x.2.1 y.2.1 = true ↔ color x = color y := by
  have h := shape x hx y hy apart
  change ChoicePath.compatible (collisions (instanceRows g)) x.2 y.2 = _ at h
  have ex : x.2 = (x.2.1,true) := Prod.ext rfl px
  have ey : y.2 = (y.2.1,true) := Prod.ext rfl py
  have compared := h
  conv at compared => lhs; rw [ex,ey,table_compatible]
  clear h
  by_cases same : color x = color y <;>
    cases bit : clash (collisions (instanceRows g)) x.2.1 y.2.1 <;> simp [bit,same] at compared ⊢

private theorem head_pair {g : Cslib.Complexity.Graph} {x y : Pick}
    {a b : Nat} {ix : x.1 < (keys g).length} {iy : y.1 < (keys g).length}
    (ax : (keys g)[x.1] = a) (by' : (keys g)[y.1] = b)
    (ex : x.2 = (headName a,true)) (ey : y.2 = (headName b,true)) :
    clash (collisions (instanceRows g)) x.2.1 y.2.1 = forbidden g.edges a b := by
  have ha : a ∈ keys g := ax ▸ List.getElem_mem ix
  have hb : b ∈ keys g := by' ▸ List.getElem_mem iy
  rw [ex,ey]
  apply Bool.eq_iff_iff.mpr
  simpa using forbidden_as_clash ha hb (i := 0) (j := 0) (by decide) (by decide)

private theorem find_guard {g : Cslib.Complexity.Graph} {removed : List Nat} (budget : removed.length ≤ g.vertices.length) :
    ∃ i < g.vertices.length+1, headName (guardKey i) ∉ removed := by
  classical
  by_contra! hit
  let guards := (List.range (g.vertices.length+1)).map (headName ∘ guardKey)
  have unique : guards.Nodup := (List.nodup_range).map (head_inj.comp key_guard_inj)
  have sub : guards ⊆ removed := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact hit i (List.mem_range.mp hi)
  have large := unique.length_le_of_subset sub
  simp [guards] at large
  omega

private theorem visible_cover {g : Cslib.Complexity.Graph} {removed : List Nat} (budget : removed.length ≤ g.vertices.length)
    (repair : Repairs (instanceRows g) removed) {u v : Nat}
    (hu : u ∈ g.vertices) (hv : v ∈ g.vertices) (h : g.toSimpleGraph.Adj u v) :
    headName (baseKey u) ∈ removed ∨ headName (baseKey v) ∈ removed := by
  by_contra! miss
  obtain ⟨color,shape⟩ := repair
  obtain ⟨i,hi,guardFree⟩ := find_guard (g := g) budget
  obtain ⟨x,hx,ix,xkey,xval⟩ := choice_at (base_in_keys hu)
  obtain ⟨y,hy,iy,ykey,yval⟩ := choice_at (base_in_keys hv)
  obtain ⟨z,hz,iz,zkey,zval⟩ := choice_at (guard_in_keys (g := g) hi)
  have xLive := keep_iff.mpr ⟨hx,by simpa [xval] using miss.1⟩
  have yLive := keep_iff.mpr ⟨hy,by simpa [yval] using miss.2⟩
  have zLive := keep_iff.mpr ⟨hz,by simpa [zval] using guardFree⟩
  have sep {p q : Pick} {ip : p.1 < (keys g).length} {iq : q.1 < (keys g).length} {a b : Nat}
      (pk : (keys g)[p.1] = a) (qk : (keys g)[q.1] = b) (apart : a ≠ b) : p.1 ≠ q.1 := by
    intro eq
    exact apart (pk.symm.trans (by simpa only [eq] using qk))
  have differentX : baseKey u ≠ guardKey i := by simp only [baseKey,guardKey]; omega
  have differentY : guardKey i ≠ baseKey v := by simp only [baseKey,guardKey]; omega
  have adjXZ : clash (collisions (instanceRows g)) x.2.1 z.2.1 = true := by
    rw [head_pair xkey zkey xval zval]
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr differentX,by simp [originalEdge,guardKey]⟩
  have adjZY : clash (collisions (instanceRows g)) z.2.1 y.2.1 = true := by
    rw [head_pair zkey ykey zval yval]
    exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr differentY,by simp [originalEdge,guardKey]⟩
  have equalXZ := (color_decodes_clash shape xLive zLive (sep xkey zkey differentX)
    (by rw [xval]) (by rw [zval])).mp adjXZ
  have equalZY := (color_decodes_clash shape zLive yLive (sep zkey ykey differentY)
    (by rw [zval]) (by rw [yval])).mp adjZY
  have adjXY := (color_decodes_clash shape xLive yLive (sep xkey ykey (fun eq => h.ne (key_base_inj eq)))
    (by rw [xval]) (by rw [yval])).mpr (equalXZ.trans equalZY)
  rw [head_pair xkey ykey xval yval,forbidden,(source_edge_iff h.ne).mpr h] at adjXY
  simp at adjXY

private def clusterColor (x : Pick) : Pick :=
  if x.2.1%3 = 0 then (0,0,false) else x

private theorem from_cover {g : Cslib.Complexity.Graph} {S : Finset Nat}
    (cover : ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, g.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    Repairs (instanceRows g) (S.toList.map (headName ∘ baseKey)) := by
  refine ⟨clusterColor,?_⟩
  intro x hx y hy diff
  obtain ⟨xp,keptX⟩ := keep_iff.mp hx
  obtain ⟨yp,keptY⟩ := keep_iff.mp hy
  obtain ⟨ix,i,hi,xval⟩ := pick_shape.mp xp
  obtain ⟨iy,j,hj,yval⟩ := pick_shape.mp yp
  have ax := List.getElem_mem ix
  have ay := List.getElem_mem iy
  have sep : (keys g)[x.1] ≠ (keys g)[y.1] := by
    intro eq
    exact diff (((keys_nodup g).getElem_inj).mp eq)
  have firstMod : x.2.1%3 = i := by rw [xval]; simp only [headName]; omega
  have secondMod : y.2.1%3 = j := by rw [yval]; simp only [headName]; omega
  have signX : x.2.2 = true := by rw [xval]
  have signY : y.2.2 = true := by rw [yval]
  have ex : x.2 = (x.2.1,true) := Prod.ext rfl signX
  have ey : y.2 = (y.2.1,true) := Prod.ext rfl signY
  change ChoicePath.compatible (collisions (instanceRows g)) x.2 y.2 = _
  rw [ex,ey,table_compatible]
  have encoded := forbidden_as_clash ax ay hi hj
  have firstName := congrArg Prod.fst xval
  have secondName := congrArg Prod.fst yval
  dsimp only at firstName secondName
  rw [← firstName,← secondName] at encoded
  have unequal : x ≠ y := fun eq => diff (congrArg Prod.fst eq)
  have sentinelX : (0,(0,false)) ≠ x := fun eq => Bool.false_ne_true ((congrArg (fun t : Pick => t.2.2) eq).trans signX)
  have sentinelY : (0,(0,false)) ≠ y := fun eq => Bool.false_ne_true ((congrArg (fun t : Pick => t.2.2) eq).trans signY)
  by_cases iz : i = 0 <;> by_cases jz : j = 0
  · have excluded : originalEdge g.edges (keys g)[x.1] (keys g)[y.1] = false := by
      apply Bool.eq_false_of_not_eq_true
      intro openEdge
      obtain ⟨u,hu,v,hv,eqU,eqV⟩ := original_edge_base ax ay openEdge
      have uv : u ≠ v := fun eq => sep (eqU.trans (eq ▸ eqV.symm))
      rw [eqU,eqV] at openEdge
      rcases cover u hu v hv ((source_edge_iff uv).mp openEdge) with deleted | deleted
      · apply keptX
        rw [firstName,eqU,iz,Nat.add_zero]
        exact List.mem_map_of_mem (Finset.mem_toList.mpr deleted)
      · apply keptY
        rw [secondName,eqV,jz,Nat.add_zero]
        exact List.mem_map_of_mem (Finset.mem_toList.mpr deleted)
    have banned : forbidden g.edges (keys g)[x.1] (keys g)[y.1] = true := by
      simp [forbidden,sep,excluded]
    simp [clusterColor,firstMod,secondMod,iz,jz,encoded.mpr ⟨iz,jz,banned⟩]
  · have stays := Bool.eq_false_of_not_eq_true (fun hit => jz (encoded.mp hit).2.1)
    simp [clusterColor,firstMod,secondMod,iz,jz,stays,sentinelY]
  · have stays := Bool.eq_false_of_not_eq_true (fun hit => iz (encoded.mp hit).1)
    simp [clusterColor,firstMod,secondMod,iz,jz,stays,sentinelX.symm]
  · have stays := Bool.eq_false_of_not_eq_true (fun hit => iz (encoded.mp hit).1)
    simp [clusterColor,firstMod,secondMod,iz,jz,stays,unequal]

theorem repair_equivalence (x : VertexCoverInstance) (budget : x.k ≤ x.graph.vertices.toFinset.card) :
    (instanceRows x.graph,x.k) ∈ RepairWithin ↔ x ∈ VertexCover := by
  rw [mem_VertexCover_iff_exists_card_le]
  constructor
  · rintro ⟨removed,spent,repair⟩
    let covered := x.graph.vertices.toFinset.filter fun v => headName (baseKey v) ∈ removed
    have mapped : covered.map ⟨headName ∘ baseKey,head_inj.comp key_base_inj⟩ ⊆ removed.toFinset := by
      intro h used
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp used
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have count : covered.card ≤ removed.length := by
      rw [← Finset.card_map (f := ⟨headName ∘ baseKey,head_inj.comp key_base_inj⟩)]
      exact (Finset.card_le_card mapped).trans (List.toFinset_card_le removed)
    have enough : removed.length ≤ x.graph.vertices.length := spent.trans (budget.trans (List.toFinset_card_le x.graph.vertices))
    refine ⟨budget,covered,fun v hv => List.mem_toFinset.mp (Finset.mem_filter.mp hv).1,?_,count.trans spent⟩
    intro u hu v hv edge
    exact (visible_cover enough repair hu hv edge).imp
      (fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu,h⟩)
      (fun h => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv,h⟩)
  · rintro ⟨_,S,_,cover,count⟩
    exact ⟨S.toList.map (headName ∘ baseKey),by simpa using count,from_cover cover⟩

theorem instance_has_model (g : Cslib.Complexity.Graph) : (instanceRows g).eval (fun v => v%3 == 1) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro row present
  rcases List.mem_append.mp present with positive | negative
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp positive
    apply (Clause.eval_eq_true_iff ..).mpr
    exact ⟨(headName a+1,true),by simp [demand],by simp [headName]⟩
  · obtain ⟨a,_,b,_,_,rfl⟩ := denial_shape.mp negative
    apply (Clause.eval_eq_true_iff ..).mpr
    exact ⟨(headName a,false),by simp [denial],by simp [headName]⟩

theorem width_legal (g : Cslib.Complexity.Graph) :
    ∀ row ∈ instanceRows g, (row.length = 2 ∨ row.length = 3) ∧ legalRow row = true := by
  intro row present
  rcases List.mem_append.mp present with positive | negative
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp positive
    exact ⟨Or.inr rfl,rfl⟩
  · obtain ⟨a,_,b,_,_,eq⟩ := denial_shape.mp negative
    refine ⟨Or.inl (by rw [eq]; rfl),?_⟩
    simp [legalRow,negative_denial negative]

#print axioms repair_equivalence
#print axioms instance_has_model
#print axioms width_legal

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.Obstructions.Budget
