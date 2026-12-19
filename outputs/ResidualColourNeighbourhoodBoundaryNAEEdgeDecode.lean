import ResidualColourNeighbourhoodBoundaryNAEEdgeReemit

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

def assemble (ts : List Tag) : Option Formula :=
  let pieces := (edges ts).map (fun e => recipe e (banks ts e))
  if pieces.all Option.isSome then some (pieces.flatMap (·.getD [])) else none

def decode (f : Formula) (h : List Nat) : Option Formula :=
  (readTags f h).bind assemble

theorem assemble_spec {ts : List Tag} {g : Formula} (found : assemble ts = some g) :
    (∀ e ∈ edges ts, ∃ chunk, recipe e (banks ts e) = some chunk) ∧
      ∀ a, g.evalNAE a = true ↔
        ∀ e ∈ edges ts, ((recipe e (banks ts e)).getD []).evalNAE a = true := by
  change (if ((edges ts).map (fun e => recipe e (banks ts e))).all Option.isSome then _ else _) = _ at found
  split at found
  next every =>
    obtain rfl := (Option.some.inj found).symm
    have chosen : ∀ e ∈ edges ts, (recipe e (banks ts e)).isSome = true := by
      simpa only [List.all_eq_true,List.forall_mem_map] using every
    refine ⟨fun e used => Option.isSome_iff_exists.mp (chosen e used),?_⟩
    intro a
    exact (CNF.evalNAE_flatMap_eq_true_iff ..).trans (by simp only [List.forall_mem_map])
  next _ => contradiction

private theorem bank_outside {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) (e : Edge) (code : Bool) (l : Lit) (used : l ∈ bank ts e code) :
    l.1 ∉ h :=
  (tags_scope read (e,code,l) (mem_bank.mp used)).2.2.2

private theorem left_hidden {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) {e : Edge} (used : e ∈ edges ts) : e.1 ∈ h := by
  obtain ⟨t,member,rfl⟩ := mem_edges.mp used
  exact (tags_scope read t member).1

private def leftEdge (ts : List Tag) (x : Nat) : Option Edge :=
  (edges ts).find? (fun e => e.1 == x)

private theorem left_edge_self {ts : List Tag} (safe : isolated (edges ts) = true)
    {e : Edge} (used : e ∈ edges ts) : leftEdge ts e.1 = some e := by
  cases found : leftEdge ts e.1 with
  | none =>
    have falseMatch := List.find?_eq_none.mp found e used
    simp at falseMatch
  | some g =>
    have seen : g ∈ edges ts := List.mem_of_find?_eq_some found
    have atG : g.1 = e.1 := beq_iff_eq.mp (List.find?_some (p := fun v : Edge => v.1 == e.1) found)
    have eq := safe_edges safe seen used (x := e.1) (Or.inl atG.symm) (Or.inl rfl)
    subst g
    rfl

private noncomputable def setSelectors (ts : List Tag) (a : Nat → Bool) (x : Nat) : Bool := by
  classical
  exact match leftEdge ts x with
    | none => a x
    | some e => match sharedAnchor (banks ts e) with
      | none => a x
      | some (r,_) => if Coherent a (banks ts e).1 then a r.1 else !(a r.1)

private theorem set_selectors_agree {f : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) (a : Nat → Bool) {x : Nat} (off : x ∉ h) :
    setSelectors ts a x = a x := by
  cases found : leftEdge ts x with
  | none => simp [setSelectors,found]
  | some e =>
    have listed : e ∈ edges ts := List.mem_of_find?_eq_some found
    have named : e.1 = x := beq_iff_eq.mp (List.find?_some (p := fun v : Edge => v.1 == x) found)
    exact (off (named ▸ left_hidden read listed)).elim

theorem assemble_projects {f g : Formula} {h : List Nat} {ts : List Tag}
    (read : readTags f h = some ts) (found : assemble ts = some g) (a : Nat → Bool) :
    Boundary f h a ↔ Boundary g h a := by
  classical
  rw [read_tags_projects read a]
  obtain ⟨recipes,assembled⟩ := assemble_spec found
  have safe := (read_tags_spec read).2.1
  constructor
  · intro blocks
    let b := setSelectors ts a
    have agreement : ∀ x ∉ h, b x = a x := fun _ off => set_selectors_agree read a off
    refine ⟨b,(assembled b).mpr fun e used => ?_,agreement⟩
    obtain ⟨output,reply⟩ := recipes e used
    rw [reply,Option.getD_some]
    rcases recipe_spec reply with ⟨rfl,_⟩ | ⟨r,s,anchor,rfl⟩
    · rfl
    · obtain ⟨hr,hs,same⟩ := shared_anchor_spec anchor
      have leftAgreement (l : Lit) (hit : l ∈ (banks ts e).1) : b l.1 = a l.1 :=
        agreement l.1 (bank_outside read e false l hit)
      have rightAgreement (l : Lit) (hit : l ∈ (banks ts e).2) : b l.1 = a l.1 :=
        agreement l.1 (bank_outside read e true l hit)
      have choice : b e.1 = if Coherent a (banks ts e).1 then a r.1 else !(a r.1) := by
        simp [b,setSelectors,left_edge_self safe used,anchor]
      have atRef : b r.1 = a r.1 := leftAgreement r hr
      have source := blocks e used
      apply emit_of_phase hr hs same
      · intro phase
        by_cases left : Coherent a (banks ts e).1
        · exact (coherent_congr leftAgreement).mpr left
        · exfalso
          rw [choice,ite_eq_right left,atRef] at phase
          cases atRef : a r.1 <;> simp [atRef] at phase
      · intro phase
        by_cases left : Coherent a (banks ts e).1
        · exfalso
          rw [choice,ite_eq_left left,atRef,Bool.xor_self] at phase
          contradiction
        · exact (coherent_congr rightAgreement).mpr (source.resolve_left left)
  · rintro ⟨b,model,agreement⟩ e used
    obtain ⟨output,reply⟩ := recipes e used
    have good := (assembled b).mp model e used
    rw [reply,Option.getD_some] at good
    have here := recipe_sound reply good
    exact (block_congr (fun l hit => agreement l.1 (bank_outside read e false l hit))
      (fun l hit => agreement l.1 (bank_outside read e true l hit))).mp here

theorem decode_projects {f g : Formula} {h : List Nat} (found : decode f h = some g) (a : Nat → Bool) :
    Boundary f h a ↔ Boundary g h a := by
  obtain ⟨ts,read,assembly⟩ := Option.bind_eq_some_iff.mp found
  exact assemble_projects read assembly a

theorem decode_sat {f g : Formula} {h : List Nat} (found : decode f h = some g) :
    f.NAESatisfiable ↔ g.NAESatisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,model,_⟩ := (decode_projects found a).mp ⟨a,good,fun _ _ => rfl⟩
    exact ⟨b,model⟩
  · rintro ⟨a,good⟩
    obtain ⟨b,model,_⟩ := (decode_projects found a).mpr ⟨a,good,fun _ _ => rfl⟩
    exact ⟨b,model⟩

theorem recipe_rows {e : Edge} {b : Banks} {g : Formula} (read : recipe e b = some g) :
    ∀ r ∈ g, r.length = 3 := by
  rcases recipe_spec read with ⟨rfl,_⟩ | ⟨l,m,_,rfl⟩
  · simp
  · intro r used
    let left := requirements b.1 l
    let right := requirements b.2 m
    change r ∈ (if useCross left right then cross l m left right
      else selected e l true left ++ selected e m false right) at used
    split at used
    · obtain ⟨_,_,found⟩ := List.mem_flatMap.mp used
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp found
      rfl
    · rcases List.mem_append.mp used with inL | inR
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp inL
        rfl
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp inR
        rfl

theorem decode_rows {f g : Formula} {h : List Nat} (found : decode f h = some g) :
    ∀ r ∈ g, r.length = 3 := by
  obtain ⟨ts,_,assembly⟩ := Option.bind_eq_some_iff.mp found
  have allRecipes := (assemble_spec assembly).1
  change (if ((edges ts).map (fun e => recipe e (banks ts e))).all Option.isSome then _ else _) = _ at assembly
  split at assembly
  next _ =>
    obtain rfl := (Option.some.inj assembly).symm
    intro r used
    obtain ⟨piece,inPieces,inPart⟩ := List.mem_flatMap.mp used
    obtain ⟨e,used,rfl⟩ := List.mem_map.mp inPieces
    obtain ⟨chunk,hChunk⟩ := allRecipes e used
    exact recipe_rows hChunk r (by simpa [hChunk] using inPart)
  next _ => contradiction

#print axioms assemble_projects
#print axioms decode_projects
#print axioms decode_sat
#print axioms decode_rows

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient

