import ResidualFanoOverlapComponents

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components

open Cslib.Logic.PL
open Projection (packet inside ports boundary triangles)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

set_option maxHeartbeats 1200000

def exposures (ls : List Located) : Graph :=
  ls.flatMap fun p => (inside p.1).map (·,p.2)

def sameOwner (q : Graph × Nat) : Bool :=
  let r := Batch.lookup q.1 q.2
  q.1.all fun p => p.1 != q.2 || p.2 == r

def hiddenByClass (q : (CNF Nat × List Site) × Graph) : List Nat :=
  (hiddenBy q.1).filter fun x => sameOwner (q.2,x)

def fragments (q : List Located × List Nat) : CNF Nat :=
  q.1.flatMap fun p => link p.2 (anchor p.1) ++ boundary (p.1,q.2)

def replaceAll (q : CNF Nat × List Site) : CNF Nat :=
  let tail := exterior q
  let located := locate q.2
  tail ++ fragments (located,hiddenByClass ((tail,q.2),exposures located))

theorem sameOwner_exact {xs : Graph} {x : Nat} :
    sameOwner (xs,x) = true ↔ ∀ r, (x,r) ∈ xs → r = Batch.lookup xs x := by
  rw [sameOwner,List.all_eq_true]
  constructor
  · intro tag r used
    have joined := tag _ used
    simpa using joined
  · rintro owners ⟨u,r⟩ used
    by_cases same : u = x
    · subst u
      simp [owners r used]
    · simp [same]

private theorem exposure_mem {ss : List Located} {p : Located} (used : p ∈ ss)
    {x : Nat} (insideSite : x ∈ inside p.1) : (x,p.2) ∈ exposures ss :=
  List.mem_flatMap.mpr ⟨p,used,List.mem_map_of_mem insideSite⟩

theorem different_classes_stay {q : CNF Nat × List Site} {p t : Located} {x : Nat}
    (one : p ∈ locate q.2) (two : t ∈ locate q.2) (first : x ∈ inside p.1)
    (second : x ∈ inside t.1) (apart : p.2 ≠ t.2) :
    x ∉ hiddenByClass (q,exposures (locate q.2)) := by
  intro hidden
  have rule := sameOwner_exact.mp (List.mem_filter.mp hidden).2
  exact apart ((rule _ (exposure_mem one first)).trans (rule _ (exposure_mem two second)).symm)

private theorem open_port {q : (CNF Nat × List Site) × Graph} {v : Nat} (live : v ∈ portBank q.1.2) :
    v ∉ hiddenByClass q := by simp [hiddenByClass,hiddenBy,live]

private theorem open_exterior {q : (CNF Nat × List Site) × Graph} {v : Nat} (live : v ∈ q.1.1.vars) :
    v ∉ hiddenByClass q := by simp [hiddenByClass,hiddenBy,live]

private theorem triangle_inside {s : Site} {t : Triple} (used : t ∈ triangles s) :
    t.2.1 ∈ inside s ∧ t.2.2 ∈ inside s := by
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inside]

theorem fragments_exact (ss : List Site) (hidden : List Nat) (a : Nat → Bool)
    (openPorts : ∀ x ∈ portBank ss,x ∉ hidden)
    (same : ∀ x ∈ hidden,sameOwner (exposures (locate ss),x) = true) :
    (fragments (locate ss,hidden)).eval a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ hidden,b x = a x) ∧ ∀ s ∈ ss,(packet s).eval b = true := by
  simp only [fragments,CNF.eval_flatMap_eq_true_iff,CNF.eval_append,Bool.and_eq_true,link_exact]
  have preserved {s : Site} (mem : s ∈ ss) {x : Nat} (hx : x ∈ ports s) : x ∉ hidden :=
    openPorts x (List.mem_flatMap.mpr ⟨s,mem,hx⟩)
  constructor
  · intro source
    let b (x : Nat) := if x ∈ hidden then !a (Batch.lookup (exposures (locate ss)) x) else a x
    have agree (x : Nat) (hx : x ∉ hidden) : b x = a x := by simp [b,hx]
    refine ⟨b,agree,?_⟩
    intro s hs
    let rep := Batch.representative (network ss) (anchor s)
    have seen : (s,rep) ∈ locate ss := located_iff.mpr ⟨hs,rfl⟩
    obtain ⟨tied,remainder⟩ := source _ seen
    obtain ⟨equalities,pairs⟩ := (Projection.boundary_pairs s hidden a).mp remainder
    have root := agree (anchor s) (preserved hs (by simp [ports]))
    have second := agree s.2.2.2.1 (preserved hs (by simp [ports]))
    have third := agree s.2.2.2.2 (preserved hs (by simp [ports]))
    have samePort := (Projection.equations_exact s a).mp equalities
    apply (packet_pairs s b).mpr
    refine ⟨(Projection.equations_exact _ _).mpr
      ⟨root.trans (samePort.1.trans second.symm),root.trans (samePort.2.trans third.symm)⟩,?_⟩
    intro t used
    have members := triangle_inside used
    have off (x : Nat) (privateName : x ∈ hidden) (localName : x ∈ inside s) :
        b x ≠ b (anchor s) := by
      have home := (sameOwner_exact.mp (same x privateName)) rep (exposure_mem seen localName)
      simp [b,privateName,← home,root,show a rep = a (anchor s) from tied]
    by_cases hx : t.2.1 ∈ hidden
    · exact Or.inl (off _ hx members.1)
    by_cases hy : t.2.2 ∈ hidden
    · exact Or.inr (off _ hy members.2)
    rw [agree _ hx,agree _ hy,root]
    exact pairs t (List.mem_filter.mpr ⟨used,by simp [hx,hy]⟩)
  · rintro ⟨b,agree,models⟩ p hp
    have hs := (located_iff.mp hp).1
    have linked := located_sound hp models
    have keepRoot := agree p.2 (openPorts _ (located_port hp))
    have keepAnchor := agree (anchor p.1) (preserved hs (by simp [ports]))
    refine ⟨keepRoot.symm.trans (linked.symm.trans keepAnchor),?_⟩
    exact (Projection.boundary_exact _ _ _ (fun _ => preserved hs)).mpr ⟨b,agree,models _ hs⟩

theorem replaceAll_exact {f : CNF Nat} {ss : List Site} (checked : ∀ s ∈ ss,
    valid (index (GlobalCut.recover f),s) = true) (a : Nat → Bool) :
    (replaceAll (f,ss)).eval a = true ↔
      ∃ b : Nat → Bool,
        (∀ x ∉ hiddenByClass ((exterior (f,ss),ss),exposures (locate ss)), b x = a x) ∧ f.eval b = true := by
  let outer := exterior (f,ss)
  let h := hiddenByClass ((outer,ss),exposures (locate ss))
  change (outer ++ fragments (locate ss,h)).eval a = true ↔ _
  have preservePorts (v : Nat) (hv : v ∈ portBank ss) : v ∉ h :=
    open_port (q := ((outer,ss),exposures (locate ss))) hv
  rw [CNF.eval_append,Bool.and_eq_true,fragments_exact ss h a preservePorts (fun _ hx => (List.mem_filter.mp hx).2)]
  have sameOutside {b : Nat → Bool} (agrees : ∀ x ∉ h,b x = a x) : outer.eval b = outer.eval a :=
    CNF.eval_congr (fun x hx => agrees x (open_exterior (q := ((outer,ss),exposures (locate ss))) hx))
  constructor
  · rintro ⟨tail,⟨b,agree,models⟩⟩
    exact ⟨b,agree,(split_exact checked _).mpr ⟨(sameOutside agree).trans tail,models⟩⟩
  · rintro ⟨b,agree,original⟩
    obtain ⟨tail,models⟩ := (split_exact checked _).mp original
    exact ⟨(sameOutside agree).symm.trans tail,b,agree,models⟩

def prepare (f : CNF Nat) : CNF Nat := replaceAll (f,catalog f)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have project (a : Nat → Bool) := replaceAll_exact (f := f) (fun _ hs => catalog_checked hs) a
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (project a).mp ha
    exact ⟨b,hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,(project a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩

theorem fragments_binary {ls : List Located} {hidden : List Nat}
    (hits : ∀ p ∈ ls, ∀ t ∈ triangles p.1, t.2.1 ∈ hidden ∨ t.2.2 ∈ hidden) :
    ∀ r ∈ fragments (ls,hidden),r.length ≤ 2 := by
  intro r used
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp used
  rcases List.mem_append.mp h with edge | localRows
  · by_cases same : p.2 = anchor p.1
    · simp [link,same] at edge
    · simp only [link,same,ite_false,ProjectionWidth.CommonQuotient.rows,
        List.mem_cons,List.not_mem_nil,or_false] at edge
      rcases edge with rfl | rfl <;> exact le_rfl
  · have empty : Projection.survivors (p.1,hidden) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t leftover
      have reach := List.mem_filter.mp leftover
      rcases hits p hp t reach.1 with onLeft | onRight
      · simp [onLeft] at reach
      · simp [onRight] at reach
    simp only [boundary,empty,List.map_nil,encodeRows,List.flatMap_nil,List.append_nil,
      Projection.equations,List.mem_cons,List.not_mem_nil,or_false] at localRows
    rcases localRows with rfl | rfl | rfl | rfl <;> exact le_rfl

theorem replaceAll_binary {q : CNF Nat × List Site}
    (outside : ∀ r ∈ exterior q,r.length ≤ 2)
    (hits : ∀ p ∈ locate q.2, ∀ t ∈ triangles p.1,
      t.2.1 ∈ hiddenByClass ((exterior q,q.2),exposures (locate q.2)) ∨
      t.2.2 ∈ hiddenByClass ((exterior q,q.2),exposures (locate q.2))) :
    ∀ r ∈ replaceAll q,r.length ≤ 2 := by
  intro r used
  exact (List.mem_append.mp used).elim (outside r) (fragments_binary hits r)

end CanonicalResidual.NAE.FanoIndex.Overlap.Components
