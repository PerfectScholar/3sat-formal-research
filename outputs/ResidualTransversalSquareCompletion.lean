import ResidualTransversalSquares

/-! Fill the missing places in each mixed variable's two sides without changing any old conflict. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open Cslib.Logic.PL
open CanonicalResidual.ConflictTransversal

abbrev Sign := Literal Nat
abbrev Offer := (Sign × Option Vertex) ⊕ (Sign × Bool)

def atSlot (key : Sign) (slot : Option Vertex) : Offer := .inl (key,slot)

def isolated (key : Sign) (which : Bool) : Offer := .inr (key,which)

def original (f : CNF Nat) (v : Vertex) : Offer := atSlot ((actual f v).getD (0,false)) (some v)

theorem original_injective (f : CNF Nat) : Function.Injective (original f) := by
  intro v w same
  exact Option.some.inj (congrArg Prod.snd (Sum.inl.inj same))

theorem original_at {f : CNF Nat} {v : Vertex} {key : Sign} (used : actual f v = some key) :
    original f v = atSlot key (some v) := by simp [original,used]

def signedSites (f : CNF Nat) (key : Sign) : List Site :=
  (sameName f key.1).filter (fun s => s.2.2 == key.2)

theorem site_signed {f : CNF Nat} {key : Sign} {s : Site} : s ∈ signedSites f key ↔
    s ∈ sites f ∧ s.2 = key := by
  simp only [signedSites,sameName,List.mem_filter,beq_iff_eq]
  exact ⟨fun ⟨⟨seen,name⟩,sign⟩ => ⟨seen,Prod.ext name sign⟩,
    fun ⟨seen,eq⟩ => ⟨⟨seen,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩⟩

theorem signed_at {f : CNF Nat} {key : Sign} {v : Vertex} : (v,key) ∈ signedSites f key ↔ actual f v = some key := by
  simp only [site_signed,and_true]
  exact site_iff

def mixed (f : CNF Nat) (v : Nat) : Bool :=
  !(signedSites f (v,true)).isEmpty && !(signedSites f (v,false)).isEmpty

def active (f : CNF Nat) : List Nat := f.vars.dedup.filter (mixed f)

theorem active_exact {f : CNF Nat} {v : Nat} : v ∈ active f ↔
    signedSites f (v,true) ≠ [] ∧ signedSites f (v,false) ≠ [] := by
  have check : mixed f v = true ↔ signedSites f (v,true) ≠ [] ∧ signedSites f (v,false) ≠ [] := by
    simp [mixed]
  rw [active,List.mem_filter,List.mem_dedup,check]
  constructor
  · exact And.right
  · rintro h
    obtain ⟨s,seen⟩ := List.exists_mem_of_ne_nil _ h.1
    have inSites := site_signed.mp seen
    have inCNF : s.2 ∈ f.flatten := by
      rw [← sites_values]
      exact List.mem_map_of_mem inSites.1
    refine ⟨?_,h⟩
    change v ∈ f.flatten.map Prod.fst
    exact List.mem_map.mpr ⟨s.2,inCNF,congrArg Prod.fst inSites.2⟩

def needsSpare (f : CNF Nat) (key : Sign) : Bool := decide ((signedSites f key).length = 1)

def side (f : CNF Nat) (key : Sign) : List Offer :=
  (signedSites f key).map (fun s => atSlot key (some s.1)) ++
    (if needsSpare f key then [atSlot key none] else [])

theorem side_member {f : CNF Nat} {key : Sign} {v : Offer} : v ∈ side f key ↔
    (∃ x, actual f x = some key ∧ v = atSlot key (some x)) ∨
      (needsSpare f key = true ∧ v = atSlot key none) := by
  rw [side,List.mem_append]
  constructor
  · rintro (real | spare)
    · obtain ⟨⟨x,old⟩,used,same⟩ := List.mem_map.mp real
      have ⟨inSites,sameKey⟩ := site_signed.mp used
      change old = key at sameKey
      subst old
      exact Or.inl ⟨x,site_iff.mp inSites,same.symm⟩
    · by_cases needed : needsSpare f key = true
      · exact Or.inr ⟨needed,by simpa [needed] using spare⟩
      · simp [needed] at spare
  · rintro (⟨x,used,rfl⟩ | ⟨needed,rfl⟩)
    · exact Or.inl (List.mem_map.mpr ⟨(x,key),signed_at.mpr used,rfl⟩)
    · exact Or.inr (by simp [needed])

theorem side_owner {f : CNF Nat} {key : Sign} {v : Offer} (found : v ∈ side f key) :
    ∃ pos, v = atSlot key pos := by
  rcases side_member.mp found with ⟨x,_,eq⟩ | ⟨_,eq⟩
  · exact ⟨some x,eq⟩
  · exact ⟨none,eq⟩

def auxKeys (f : CNF Nat) : List Sign :=
  ((active f).flatMap fun v => [(v,true),(v,false)]).filter (needsSpare f)

theorem auxKeys_exact {f : CNF Nat} {key : Sign} : key ∈ auxKeys f ↔
    key.1 ∈ active f ∧ needsSpare f key = true := by
  rw [auxKeys,List.mem_filter,List.mem_flatMap]
  have keys : (∃ v ∈ active f, key ∈ [(v,true),(v,false)]) ↔ key.1 ∈ active f := by
    constructor
    · rintro ⟨v,used,which⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at which
      rcases which with rfl | rfl <;> exact used
    · intro used
      obtain ⟨v,sign⟩ := key
      exact ⟨v,used,by cases sign <;> simp⟩
  rw [keys]

def auxBlock (key : Sign) : List Offer := [atSlot key none,isolated key false,isolated key true]

def filledBlocks (f : CNF Nat) : List (List Offer) :=
  (blocks f).map (List.map (original f)) ++ (auxKeys f).map auxBlock

def cells (f : CNF Nat) : List (Cell Offer) := (active f).map (fun v => (side f (v,true),side f (v,false)))

def completeGraph (f : CNF Nat) : Instance Offer := (filledBlocks f,edges (cells f))

theorem old_edge_preserved {f : CNF Nat} {u v : Vertex} (conflict : (u,v) ∈ (encode f).2) :
    (original f u,original f v) ∈ (completeGraph f).2 := by
  obtain ⟨a,b,atU,atV,pos,neg,same⟩ := edge_iff.mp conflict
  have atPos : actual f u = some (a.1,true) := atU.trans (congrArg some (Prod.ext rfl pos))
  have atNeg : actual f v = some (a.1,false) := atV.trans (congrArg some (Prod.ext same.symm neg))
  have also : a.1 ∈ active f := active_exact.mpr
    ⟨List.ne_nil_of_mem (signed_at.mpr atPos),List.ne_nil_of_mem (signed_at.mpr atNeg)⟩
  exact edge_mem.mpr ⟨_,List.mem_map_of_mem also,
    side_member.mpr (Or.inl ⟨u,atPos,original_at atPos⟩),
    side_member.mpr (Or.inl ⟨v,atNeg,original_at atNeg⟩)⟩

theorem complete_exact (f : CNF Nat) : HasTransversal (completeGraph f) ↔ HasTransversal (encode f) := by
  constructor
  · rintro ⟨pick,hits,indep⟩
    refine ⟨fun v => pick (original f v),?_,?_⟩
    · intro B used
      obtain ⟨x,found,chosen⟩ := hits (B.map (original f))
        (List.mem_append_left _ (List.mem_map_of_mem used))
      obtain ⟨v,inBlock,rfl⟩ := List.mem_map.mp found
      exact ⟨v,inBlock,chosen⟩
    · rintro ⟨u,v⟩ used chosen
      exact indep _ (old_edge_preserved used) chosen
  · rintro ⟨pick,hits,indep⟩
    let selected (v : Offer) : Bool := v.elim (fun q => q.2.elim false pick) (fun _ => true)
    refine ⟨selected,?_,?_⟩
    · intro B used
      rcases List.mem_append.mp used with main | aux
      · obtain ⟨originalBlock,source,rfl⟩ := List.mem_map.mp main
        obtain ⟨v,inBlock,chosen⟩ := hits originalBlock source
        exact ⟨original f v,List.mem_map_of_mem inBlock,chosen⟩
      · obtain ⟨key,_,rfl⟩ := List.mem_map.mp aux
        exact ⟨isolated key false,by simp [auxBlock],rfl⟩
    · rintro ⟨u,v⟩ used first
      obtain ⟨c,inCells,left,right⟩ := edge_mem.mp used
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp inCells
      rcases side_member.mp left with ⟨a,atA,rfl⟩ | ⟨_,rfl⟩
      · rcases side_member.mp right with ⟨b,atB,rfl⟩ | ⟨_,rfl⟩
        · exact indep (a,b) (edge_iff.mpr ⟨(x,true),(x,false),atA,atB,rfl,rfl,rfl⟩) first
        · rfl
      · cases first

theorem complete_sat (f : CNF Nat) : HasTransversal (completeGraph f) ↔ f.Satisfiable :=
  (complete_exact f).trans (encode_exact f)

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.complete_sat
