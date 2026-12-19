import ResidualBinaryTorsoPathDiscovery

namespace CanonicalResidual.BinaryTorsoPath.Discovery

open Cslib.Logic.PL Cslib.Complexity

private theorem mem_keys {f : CNF Nat} {k : Key} :
    k ∈ rawKeys f ↔ ∃ r ∈ f,r.map Prod.fst = k ∧ fullKey k = true := by
  constructor
  · intro used
    obtain ⟨h,pass⟩ := List.mem_filter.mp used
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
    exact ⟨r,hr,eq,pass⟩
  · rintro ⟨r,hr,eq,pass⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,hr,eq⟩,pass⟩

theorem hasChain_of_same_rows {f g : CNF Nat} (same : ∀ r,r ∈ f ↔ r ∈ g)
    (valid : HasChain f) : HasChain g := by
  obtain ⟨first,last,bags,ok,keys,cover⟩ := valid
  have keyEq (k : Key) : k ∈ rawKeys f ↔ k ∈ rawKeys g := by simp only [mem_keys,same]
  exact ⟨first,last,bags,ok,⟨fun k hk => keys.1 k ((keyEq k).mpr hk),
    fun b hb => by obtain ⟨k,hk,hp⟩ := keys.2 b hb; exact ⟨k,(keyEq k).mp hk,hp⟩⟩,
    fun r h => cover r ((same r).mpr h)⟩

private def renameBag (ρ : Nat → Nat) (g : Cell) : Cell :=
  ((ρ (left g),ρ (mid g),ρ (right g)),[])

private theorem rename_valid {first last : Nat} {gs : List Cell} {ρ : Nat → Nat}
    (inj : Function.Injective ρ) (ok : Valid first last gs) :
    Valid (ρ first) (ρ last) (gs.map (renameBag ρ)) := by
  have hnames : names (ρ first) (gs.map (renameBag ρ)) = (names first gs).map ρ := by
    simp [names,List.flatMap_map,List.map_flatMap,renameBag,mid,right]
  have order := congrArg (List.map ρ) ok.2.1
  change (gs.map left ++ [last]).map ρ = (first :: gs.map right).map ρ at order
  refine ⟨hnames ▸ ok.1.map inj,?_ ,?_⟩
  · simpa only [aligned,renameBag,List.map_map,List.map_append,List.map_cons,List.map_nil,
      Function.comp_def,left,mid,right] using order
  · intro g hg
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hg
    rfl

private theorem renamed_key (ρ : Nat → Nat) (r : Clause Nat) :
    (r.relabel ρ).map Prod.fst = (r.map Prod.fst).map ρ := by
  simp [Clause.relabel,List.map_map,Function.comp_def]

private theorem fullKey_map {ρ : Nat → Nat} (inj : Function.Injective ρ) (k : Key) :
    fullKey (k.map ρ) = true ↔ fullKey k = true := by
  simp [fullKey,Bool.and_eq_true,List.nodup_map_iff inj]

theorem pointed_chain_relabel {f : CNF Nat} {first last : Nat} {ρ : Nat → Nat}
    (inj : Function.Injective ρ)
    (shape : ∃ gs,Valid first last gs ∧ Matches gs (rawKeys f) ∧
      ∀ r ∈ f, ∃ g ∈ gs,rowFits g.1 r = true) :
    ∃ gs, Valid (ρ first) (ρ last) gs ∧ Matches gs (rawKeys (f.relabel ρ)) ∧
      ∀ r ∈ f.relabel ρ, ∃ g ∈ gs,rowFits g.1 r = true := by
  obtain ⟨gs,ok,m,cover⟩ := shape
  refine ⟨gs.map (renameBag ρ),rename_valid inj ok,⟨?_,?_⟩,?_⟩
  · intro k hk
    obtain ⟨r,hr,rfl,hfull⟩ := mem_keys.mp hk
    change r ∈ f.map (Clause.relabel ρ) at hr
    obtain ⟨src,srcIn,eq⟩ := List.mem_map.mp hr
    subst r
    rw [renamed_key] at hfull ⊢
    have hraw : src.map Prod.fst ∈ rawKeys f :=
      mem_keys.mpr ⟨src,srcIn,rfl,(fullKey_map inj _).mp hfull⟩
    obtain ⟨g,hg,hp⟩ := m.1 _ hraw
    exact ⟨renameBag ρ g,List.mem_map_of_mem hg,hp.map ρ⟩
  · intro b hb
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,hk,hp⟩ := m.2 g hg
    obtain ⟨r,hr,rfl,hfull⟩ := mem_keys.mp hk
    refine ⟨(r.map Prod.fst).map ρ,mem_keys.mpr
      ⟨r.relabel ρ,List.mem_map_of_mem hr,renamed_key ρ r,(fullKey_map inj _).mpr hfull⟩,hp.map ρ⟩
  · intro r hr
    change r ∈ f.map (Clause.relabel ρ) at hr
    obtain ⟨src,srcIn,eq⟩ := List.mem_map.mp hr
    subst r
    obtain ⟨g,hg,fit⟩ := cover src srcIn
    refine ⟨renameBag ρ g,List.mem_map_of_mem hg,(scoped_exact ..).mpr ?_⟩
    intro l hl
    change l ∈ src.map (Prod.map ρ id) at hl
    obtain ⟨old,oldIn,eq⟩ := List.mem_map.mp hl
    subst l
    exact List.mem_map_of_mem ((scoped_exact ..).mp fit old oldIn)

theorem hasChain_relabel {f : CNF Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (shape : HasChain f) : HasChain (f.relabel ρ) := by
  obtain ⟨first,last,witness⟩ := shape
  exact ⟨ρ first,ρ last,pointed_chain_relabel inj witness⟩

open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open PairSearch (path)
open PairSearch.PathBarrier (row row_mem path_row path_sat)

theorem path_pointed_chain (n : Nat) :
    ∃ gs,Valid 0 (2*n) gs ∧ Matches gs (rawKeys (path n)) ∧
      ∀ r ∈ path n, ∃ g ∈ gs,rowFits g.1 r = true := by
  let gs := layout (path n) 0 n
  have loc {g : Cell} : g ∈ gs ↔ ∃ i < n,cell (path n) i = g := by
    simp only [gs,layout,← List.range_eq_range',List.mem_map,List.mem_range]
  have rowFull (i : Nat) (b : Bool) : fullKey ((row i b).map Prod.fst) = true := by
    simp [row,fullKey]
  refine ⟨gs,by simpa using layout_valid (path n) 0 n,⟨?_,?_⟩,?_⟩
  · intro k hk
    obtain ⟨r,hr,rfl,_⟩ := mem_keys.mp hk
    obtain ⟨i,hi,b,rfl⟩ := path_row hr
    exact ⟨cell (path n) i,loc.mpr ⟨i,hi,rfl⟩,.refl _⟩
  · intro g hg
    obtain ⟨i,hi,rfl⟩ := loc.mp hg
    exact ⟨(row i true).map Prod.fst,mem_keys.mpr ⟨row i true,row_mem hi true,rfl,rowFull i true⟩,.refl _⟩
  · intro r hr
    obtain ⟨i,hi,b,rfl⟩ := path_row hr
    exact ⟨cell (path n) i,loc.mpr ⟨i,hi,rfl⟩,by simp [rowFits,fits,rows,left,mid,right,cell,row]⟩

theorem path_hasChain (n : Nat) : HasChain (path n) :=
  ⟨0,2*n,path_pointed_chain n⟩

theorem rearranged_path_accepted {n : Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {f : CNF Nat} (perm : f.Perm ((path n).relabel ρ)) : attempt f = some true := by
  have shape := hasChain_of_same_rows (fun r => perm.mem_iff.symm) (hasChain_relabel inj (path_hasChain n))
  have sat : f.Satisfiable := by
    obtain ⟨a,ha⟩ := (CNF.satisfiable_relabel inj (path n)).mpr (path_sat n)
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp ha _ (perm.mem_iff.mp hr))⟩
  obtain ⟨b,h,hb⟩ := attempt_complete shape
  exact (hb.mpr sat) ▸ h

private def twist (v : Nat) : Nat := 64 + (v+1)*(v+1)

private def positive : CNF Nat :=
  TwoTerminal.bits.map (fun p => [(0,p.1),(1,p.2),(2,true)]) ++
  TwoTerminal.bits.map (fun p => [(2,true),(3,p.1),(4,p.2)])

private def negative : CNF Nat :=
  TwoTerminal.bits.map (fun p => [(0,p.1),(1,p.2),(2,true)]) ++
  TwoTerminal.bits.map (fun p => [(2,false),(3,p.1),(4,p.2)])

private def shuffle (f : CNF Nat) : CNF Nat := ((f.relabel twist).map List.reverse).reverse

theorem renamed_signed_controls :
    attempt (shuffle positive) = some true ∧ attempt (shuffle negative) = some false := by
  exact ⟨rfl,rfl⟩

private def branched : CNF Nat :=
  [[(0,true),(11,true),(12,true)],[(0,false),(21,true),(22,true)],[(0,true),(31,true),(32,true)]]

theorem three_way_open : attempt branched = none := by rfl

end CanonicalResidual.BinaryTorsoPath.Discovery
