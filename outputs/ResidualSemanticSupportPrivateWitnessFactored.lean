import ResidualSemanticSupportPrivateWitnessFactoredFlood

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open Large (Correct correct_iff_sat localQuery local_query_correct orient orient_complete binary)
open ProjectionWidth
open ProjectionWidth.HullSplit (pieces piece_scope)
open PhaseJoin.Cofactor.HornBlock.Orientation (Renamable)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

abbrev Reply := Option (Option Names)
abbrev BlockCache := List (CNF Nat × Reply)
abbrev Plan := List (CNF Nat × List (CNF Nat))

def blocks (g : CNF Nat) : List (CNF Nat) :=
  (if g.contains [] then [[[]]] else []) ++ (floodPieces g).map Prod.snd

private theorem classify_block {f g : CNF Nat} (seen : g ∈ blocks f) :
    (g = [[]] ∧ [] ∈ f) ∨ ∃ s ∈ Component.zones f, g = localRows f s := by
  rcases List.mem_append.mp seen with sentinel | ordinary
  · by_cases h : [] ∈ f
    · exact Or.inl ⟨by simpa [h] using sentinel,h⟩
    · simp [h] at sentinel
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ordinary
    rw [flood_pieces_eq] at hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    exact Or.inr ⟨s,hs,rfl⟩

theorem block_subformula {f g : CNF Nat} (seen : g ∈ blocks f) : g ⊆ f := by
  intro r hr
  rcases classify_block seen with ⟨rfl,h⟩ | ⟨s,_,rfl⟩
  · have eq : r = [] := List.mem_singleton.mp hr
    simpa [eq] using h
  · exact (TwoTerminal.mem_local.mp hr).1

theorem blocks_cover {f : CNF Nat} {r : Clause Nat} (row : r ∈ f) :
    ∃ g ∈ blocks f, r ∈ g := by
  by_cases empty : r = []
  · subst r
    exact ⟨[[]],List.mem_append_left _ (by simp [row]),by simp⟩
  · obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r empty
    have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,row,l.2,hl⟩)
    let s := Component.zone f (Component.links f) l.1
    have shown : (s,localRows f s) ∈ floodPieces f := by
      rw [flood_pieces_eq]
      exact List.mem_map_of_mem (Component.zone_in_zones live)
    exact ⟨localRows f s,List.mem_append_right _ (List.mem_map_of_mem shown),
      TwoTerminal.mem_local.mpr ⟨row,l,hl,Component.zone_seed live⟩⟩

private theorem block_overlap {f g h : CNF Nat} {v : Nat}
    (gHere : g ∈ blocks f) (hHere : h ∈ blocks f)
    (vg : v ∈ g.distinctVars) (vh : v ∈ h.distinctVars) : g = h := by
  have loc {x : CNF Nat} (hx : x ∈ blocks f) (vx : v ∈ x.distinctVars) :
      ∃ s ∈ Component.zones f,x = localRows f s ∧ v ∈ s := by
    rcases classify_block hx with ⟨rfl,_⟩ | ⟨s,hs,rfl⟩
    · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp vx)
      have empty : r = [] := List.mem_singleton.mp hr
      simp [empty] at hl
    · obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp vx)
      exact ⟨s,hs,rfl,piece_scope hs hr (v,b) hl⟩
  obtain ⟨s,hs,rfl,vs⟩ := loc gHere vg
  obtain ⟨t,ht,rfl,vt⟩ := loc hHere vh
  obtain ⟨u,_,ru⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  obtain ⟨w,_,rw⟩ := List.mem_map.mp (List.mem_dedup.mp ht)
  subst s
  subst t
  rw [Component.zone_eq_on_overlap vs vt]

def solveBlock (k : Nat) (g : CNF Nat) : Reply :=
  (localQuery k g).map (Option.map (fun w => w.filter g.distinctVars.contains))

def Certified (g : CNF Nat) : Reply → Prop
  | none => True
  | some none => ¬ g.Satisfiable
  | some (some w) => g.eval w.contains = true ∧ w ⊆ g.distinctVars

theorem block_certified (k : Nat) (g : CNF Nat) : Certified g (solveBlock k g) := by
  cases h : localQuery k g with
  | none => simp [solveBlock,h,Certified]
  | some found =>
    have good := local_query_correct h
    cases found with
    | none =>
      have no : ¬ g.Satisfiable := good
      simpa [solveBlock,h,Certified] using no
    | some w =>
      have eq : g.eval (w.filter g.distinctVars.contains).contains = g.eval w.contains := by
        apply CNF.eval_congr
        intro v hv
        apply Bool.eq_iff_iff.mpr
        simp [CNF.mem_distinctVars.mpr hv]
      have inScope : w.filter g.distinctVars.contains ⊆ g.distinctVars := fun _ used =>
        List.contains_iff_mem.mp (List.mem_filter.mp used).2
      have model : g.eval w.contains = true := good
      simpa [solveBlock,h,Certified] using And.intro (eq.trans model) inScope

theorem solve_block_total {k : Nat} {g : CNF Nat}
    (easy : binary g = true ∨ Renamable g ∨ g.distinctVars.length ≤ k) :
    (solveBlock k g).isSome = true := by
  rcases easy with b | horn | cap
  · simp [solveBlock,Large.localQuery,b]
  · obtain ⟨m,on⟩ := Option.isSome_iff_exists.mp ((orient_complete g).mpr horn)
    by_cases b : binary g = true <;> simp [solveBlock,Large.localQuery,b,on]
  · by_cases b : binary g = true
    · simp [solveBlock,Large.localQuery,b]
    · cases on : orient g <;> simp [solveBlock,Large.localQuery,b,on,cap]

def chooseWord (r : Reply) : Option Names := r.bind id

def assemble (rs : List Reply) : Reply :=
  if rs.any (fun r => r == some none) then some none
  else if rs.all (fun r => (chooseWord r).isSome) then
    some (some (rs.flatMap (fun r => (chooseWord r).getD [])))
  else none

theorem assembled_correct {f : CNF Nat} {read : CNF Nat → Reply} {w : Option Names}
    (good : ∀ g ∈ blocks f, Certified g (read g))
    (result : assemble ((blocks f).map read) = some w) : Correct f w := by
  unfold assemble at result
  split at result
  · rename_i no
    obtain ⟨g,used,h⟩ := by
      simpa only [List.any_map,List.any_eq_true,Function.comp_apply,beq_iff_eq] using no
    have impossible := good g used
    rw [h] at impossible
    cases Option.some.inj result
    rintro ⟨a,full⟩
    apply impossible
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr
      fun r hr => (CNF.eval_eq_true_iff ..).mp full r (block_subformula used hr)⟩
  · split at result
    · rename_i all
      cases Option.some.inj result
      have words (g : CNF Nat) (used : g ∈ blocks f) :
          ∃ word, read g = some (some word) := by
        have ok := List.all_eq_true.mp all (read g) (List.mem_map_of_mem used)
        cases h : read g with
        | none => simp [h,chooseWord] at ok
        | some answer =>
          cases answer with
          | none => simp [h,chooseWord] at ok
          | some word => exact ⟨word,rfl⟩
      let union := ((blocks f).map read).flatMap (fun r => (chooseWord r).getD [])
      have every (g : CNF Nat) (used : g ∈ blocks f) : g.eval union.contains = true := by
        obtain ⟨word,h⟩ := words g used
        have gives := good g used
        rw [h] at gives
        have same : g.eval union.contains = g.eval word.contains := by
          apply CNF.eval_congr
          intro v hv
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem]
          constructor
          · intro hvUnion
            obtain ⟨r,seen,here⟩ := List.mem_flatMap.mp hvUnion
            obtain ⟨b,inBlocks,rfl⟩ := List.mem_map.mp seen
            obtain ⟨other,hb⟩ := words b inBlocks
            have inOther : v ∈ other := by simpa [hb,chooseWord] using here
            have sound := good b inBlocks
            rw [hb] at sound
            have vb : v ∈ b.distinctVars := sound.2 inOther
            have eq := block_overlap inBlocks used vb (CNF.mem_distinctVars.mpr hv)
            subst b
            rw [h] at hb
            have sameWord := Option.some.inj (Option.some.inj hb)
            simpa [sameWord] using inOther
          · intro here
            exact List.mem_flatMap.mpr
              ⟨read g,List.mem_map_of_mem used,by simpa [h,chooseWord] using here⟩
        exact same.trans gives.1
      apply (CNF.eval_eq_true_iff ..).mpr
      intro row used
      obtain ⟨g,seen,located⟩ := blocks_cover used
      exact (CNF.eval_eq_true_iff ..).mp (every g seen) row located
    · contradiction

theorem assemble_negative {rs : List Reply} (has : some none ∈ rs) : assemble rs = some none := by
  have known : rs.any (fun r => r == some none) = true := List.any_eq_true.mpr ⟨_,has,beq_self_eq_true _⟩
  simp [assemble,known]

theorem assemble_total {rs : List Reply} (known : ∀ r ∈ rs,r.isSome = true) :
    (assemble rs).isSome = true := by
  by_cases no : some none ∈ rs
  · rw [assemble_negative no]; rfl
  · have all : rs.all (fun r => (chooseWord r).isSome) = true := by
      apply List.all_eq_true.mpr
      intro r here
      have ready := known r here
      cases r with
      | none => simp at ready
      | some reply =>
        cases reply with
        | none => exact (no here).elim
        | some _ => rfl
    simp [assemble,all,no]

def plan (fs : List (CNF Nat)) : Plan := fs.map (fun g => (g,blocks g))

def blockKeys (ps : Plan) : List (CNF Nat) := (ps.flatMap Prod.snd).dedup

def solvePool (k : Nat) (ps : Plan) : BlockCache :=
  (blockKeys ps).map (fun g => (g,solveBlock k g))

def fetch (ca : BlockCache) (g : CNF Nat) : Reply :=
  (ca.find? (fun r => r.1 == g)).bind Prod.snd

theorem block_keys_occurrences (ps : Plan) : (blockKeys ps).length ≤ (ps.flatMap Prod.snd).length :=
  (List.dedup_sublist (ps.flatMap Prod.snd)).length_le

theorem fetch_pool {k : Nat} {ps : Plan} {g : CNF Nat} (seen : g ∈ blockKeys ps) :
    fetch (solvePool k ps) g = solveBlock k g := by
  unfold fetch solvePool
  cases h : ((blockKeys ps).map (fun x => (x,solveBlock k x))).find? (fun r => r.1 == g) with
  | none =>
    have now := List.mem_map_of_mem (f := fun x => (x,solveBlock k x)) seen
    have absent := List.find?_eq_none.mp h (g,solveBlock k g) now
    simp at absent
  | some result =>
    have selected := List.mem_of_find?_eq_some h
    have same := beq_iff_eq.mp
      (List.find?_some (p := fun (r : CNF Nat × Reply) => r.1 == g) h)
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp selected
    change x = g at same
    subst x
    rfl

def responses (ca : BlockCache) (ps : Plan) : Cache :=
  ps.flatMap (fun p => ((assemble (p.2.map (fetch ca))).map (fun w => (p.1,w))).toList)

def make (k : Nat) (req : TableInput) : Option Profile :=
  let ps := plan (keys req)
  let values := responses (solvePool k ps) ps
  if values.length = ps.length then some (req,values) else none

private theorem mem_block_keys {fs : List (CNF Nat)} {f g : CNF Nat}
    (used : f ∈ fs) (block : g ∈ blocks f) : g ∈ blockKeys (plan fs) :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(f,blocks f),List.mem_map_of_mem used,block⟩)

theorem responses_keys (ca : BlockCache) (ps : Plan) :
    (responses ca ps).map Prod.fst =
      (ps.filter (fun p => (assemble (p.2.map (fetch ca))).isSome)).map Prod.fst := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have expand : responses ca (p::rest) =
        ((assemble (p.2.map (fetch ca))).map (fun w => (p.1,w))).toList ++ responses ca rest := rfl
    rw [expand,List.map_append,ih]
    cases h : assemble (p.2.map (fetch ca)) <;> simp [h]

theorem responses_correct {k : Nat} {fs : List (CNF Nat)} {g : CNF Nat} {word : Option Names}
    (found : (g,word) ∈ responses (solvePool k (plan fs)) (plan fs)) : Correct g word := by
  obtain ⟨p,hp,returning⟩ := List.mem_flatMap.mp found
  obtain ⟨f,seen,rfl⟩ := List.mem_map.mp hp
  cases h : assemble ((blocks f).map (fetch (solvePool k (plan fs)))) with
  | none =>
    change (g,word) ∈ (Option.map (fun w => (f,w))
      (assemble ((blocks f).map (fetch (solvePool k (plan fs)))))).toList at returning
    simp [h] at returning
  | some answer =>
    change (g,word) ∈ (Option.map (fun w => (f,w))
      (assemble ((blocks f).map (fetch (solvePool k (plan fs)))))).toList at returning
    have same : g = f ∧ word = answer := by simpa [h] using returning
    rcases same with ⟨rfl,rfl⟩
    apply assembled_correct ?_ h
    intro child inside
    rw [fetch_pool (mem_block_keys seen inside)]
    exact block_certified k child

theorem make_valid {k : Nat} {req : TableInput} {p : Profile} (hit : make k req = some p) :
    Large.CacheValid req p := by
  let ps := plan (keys req)
  let ca := solvePool k ps
  let kept := responses ca ps
  change (if kept.length = ps.length then some (req,kept) else none) = some p at hit
  split at hit
  · rename_i everything
    cases Option.some.inj hit
    refine ⟨rfl,?_⟩
    intro g used
    have noDrop : ps.filter (fun entry => (assemble (entry.2.map (fetch ca))).isSome) = ps := by
      apply List.filter_sublist.eq_of_length
      have adj := congrArg List.length (responses_keys ca ps)
      rw [List.length_map,List.length_map] at adj
      exact adj.symm.trans everything
    have equal : kept.map Prod.fst = keys req := by
      rw [responses_keys,noDrop]
      change ((keys req).map (fun g => (g,blocks g))).map Prod.fst = _
      rw [List.map_map]
      exact List.map_id _
    have occurs : g ∈ kept.map Prod.fst := equal.symm ▸ used
    unfold lookup
    cases found : kept.find? (fun r => r.1 == g) with
    | none =>
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp occurs
      have impossible := List.find?_eq_none.mp found r hr
      simp [eq] at impossible
    | some r =>
      have eq := beq_iff_eq.mp
        (List.find?_some (p := fun (r : CNF Nat × Option Names) => r.1 == g) found)
      obtain ⟨other,w⟩ := r
      change other = g at eq
      subst other
      exact responses_correct (List.mem_of_find?_eq_some found)
  · contradiction

theorem make_total {k : Nat} {req : TableInput}
    (each : ∀ f ∈ keys req, (∃ g ∈ blocks f, solveBlock k g = some none) ∨
      (∀ g ∈ blocks f, (solveBlock k g).isSome = true)) :
    (make k req).isSome = true := by
  let ps := plan (keys req)
  let ca := solvePool k ps
  have all : ∀ p ∈ ps,(assemble (p.2.map (fetch ca))).isSome = true := by
    intro p used
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp used
    rcases each g hg with ⟨block,seen,no⟩ | yes
    · have selected : some none ∈ (blocks g).map (fetch ca) := List.mem_map.mpr
        ⟨block,seen,by rw [fetch_pool (mem_block_keys hg seen),no]⟩
      rw [assemble_negative selected]
      rfl
    · apply assemble_total
      intro w ready
      obtain ⟨block,seen,rfl⟩ := List.mem_map.mp ready
      rw [fetch_pool (mem_block_keys hg seen)]
      exact yes block seen
  have full : (responses ca ps).length = ps.length := by
    rw [← List.length_map (f := Prod.fst),responses_keys,List.filter_eq_self.mpr all,List.length_map]
  change (if (responses ca ps).length = ps.length then some (req,responses ca ps) else none).isSome = true
  simp [full]

theorem make_total_on_easy_blocks {k : Nat} {req : TableInput}
    (each : ∀ f ∈ keys req, ∀ g ∈ blocks f,
      binary g = true ∨ Renamable g ∨ g.distinctVars.length ≤ k) :
    (make k req).isSome = true :=
  make_total (fun f hf => Or.inr (fun g hg => solve_block_total (each f hf g hg)))

theorem pool_size (k : Nat) (ps : Plan) :
    (solvePool k ps).length = (blockKeys ps).length := by simp [solvePool]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Factored
