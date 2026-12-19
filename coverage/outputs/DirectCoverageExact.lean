
import K33Coverage
import ResidualChoiceHallInducedNative

namespace CanonicalResidual.Coverage

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal
open BinaryAffine (Lit binaryCore boundary summary blocked)

theorem graph_edge_iff {table rows : CNF Nat} {u v : Vertex} :
    (u,v) ∈ (graphWith table rows).2 ↔
      ∃ l m, actual rows u = some l ∧ actual rows v = some m ∧
        u.1 < v.1 ∧ ChoicePath.compatible table l m = false := by
  constructor
  · intro h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    have dx : x.1 = u := congrArg Prod.fst eq
    have dy : y.1 = v := congrArg Prod.snd eq
    obtain ⟨used,hit⟩ := List.mem_filter.mp hy
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hit
    exact ⟨x.2,y.2,dx ▸ site_iff.mp hx,dy ▸ site_iff.mp used,dx ▸ dy ▸ hit.1,hit.2⟩
  · rintro ⟨l,m,hl,hm,lt,conflict⟩
    refine List.mem_flatMap.mpr ⟨(u,l),site_iff.mpr hl,?_⟩
    exact List.mem_map.mpr ⟨(v,m),List.mem_filter.mpr ⟨site_iff.mpr hm,by simp [lt,conflict]⟩,rfl⟩

private theorem actual_slot (rows : CNF Nat) (i : Fin rows.length) (j : Nat) (hj : j < rows[i.val].length) :
    actual rows (i.val,j) = some rows[i.val][j] := by
  simp [actual,List.getElem?_eq_getElem hj]

theorem graph_model_iff (table rows : CNF Nat) :
    HasTransversal (graphWith table rows) ↔
      ChoicePair.Model (rows.zipIdx,ChoicePair.initialRelation table (ChoicePair.options rows.zipIdx)) := by
  classical
  rw [ChoiceRelaxation.model_iff_picks]
  constructor
  · rintro ⟨a,meets,indep⟩
    have visit (i : Fin rows.length) :
        ∃ j, j < rows[i.val].length ∧ a (i.val,j) = true := by
      have ib := ChoiceMatching.at_zip rows i
      obtain ⟨v,hv,yes⟩ := meets (block (rows[i.val],i.val)) (List.mem_map_of_mem ib)
      have p := block_iff.mp hv
      refine ⟨v.2,p.2,?_⟩
      exact (Prod.ext p.1 rfl : v = (i.val,v.2)) ▸ yes
    choose j hj chosen using visit
    let pick : ChoiceRelaxation.Pick rows := fun i => rows[i.val][j i]'(hj i)
    have asc (i k : Fin rows.length) (lt : i.val < k.val) :
        ChoicePath.compatible table (pick i) (pick k) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro conflict
      have e : ((i.val,j i),(k.val,j k)) ∈ (graphWith table rows).2 := graph_edge_iff.mpr
        ⟨pick i,pick k,actual_slot rows i _ (hj i),actual_slot rows k _ (hj k),lt,conflict⟩
      exact Bool.false_ne_true ((indep _ e (chosen i)).symm.trans (chosen k))
    refine ⟨pick,fun i => List.getElem_mem (hj i),?_⟩
    intro i k neq
    rcases lt_or_gt_of_ne (fun h => neq (Fin.ext h)) with lt | gt
    · exact asc i k lt
    · exact (ChoiceLeaf.compatible_symm table _ _).trans (asc k i gt)
  · rintro ⟨pick,offers,pairs⟩
    have lift (i : Fin rows.length) : ∃ j : Nat, ∃ hj : j < rows[i.val].length, rows[i.val][j] = pick i := by
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (offers i)
      exact ⟨j,hj,eq⟩
    choose j hj exactPick using lift
    let a (v : Vertex) : Bool := decide (∃ i : Fin rows.length, (i.val,j i) = v)
    refine ⟨a,?_,?_⟩
    · intro B used
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
      obtain ⟨inside,eq⟩ := ChoiceMatching.read_zip hd
      let i : Fin rows.length := ⟨d.2,inside⟩
      refine ⟨(i.val,j i),block_iff.mpr ⟨rfl,?_⟩,decide_eq_true ⟨i,rfl⟩⟩
      exact eq ▸ hj i
    · intro e used yes
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨i,vi⟩ := of_decide_eq_true yes
      obtain ⟨k,vk⟩ := of_decide_eq_true hit
      obtain ⟨l,m,hl,hm,lt,no⟩ := graph_edge_iff.mp used
      rw [← vi] at hl lt
      rw [← vk] at hm lt
      have eqL : l = pick i := (Option.some.inj (hl.symm.trans (actual_slot rows i _ (hj i)))).trans (exactPick i)
      have eqR : m = pick k := (Option.some.inj (hm.symm.trans (actual_slot rows k _ (hj k)))).trans (exactPick k)
      rw [eqL,eqR,pairs i k (fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h))] at no
      contradiction

private theorem no_pins_trim (table rows : CNF Nat) :
    PinnedChoices.trim table [] rows = ChoiceLeaf.trim table rows := rfl

theorem direct_exact (f : CNF Nat) (live : (binaryCore f).Satisfiable) :
    HasTransversal (directGraph f) ↔ f.Satisfiable := by
  let names := boundary f
  let core := binaryCore f
  let rows := ChoicePath.remaining f
  let table := summary core names
  have scope : ChoiceLeaf.Scoped names rows := by
    intro r hr l hl
    exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩))
  unfold directGraph
  change HasTransversal (graphWith table (PinnedChoices.trim table [] rows)) ↔ f.Satisfiable
  rw [no_pins_trim, graph_model_iff]
  change ChoicePair.Model (ChoicePair.start table rows) ↔ f.Satisfiable
  rw [ChoicePair.start_exact (BinaryAffine.binaryCore_width f) live scope]
  change (∃ a, core.eval a = true ∧ rows.eval a = true) ↔ f.Satisfiable
  constructor
  · rintro ⟨a,base,wide⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    by_cases short : r.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mpr ⟨hr,decide_eq_true short⟩)
    · exact (CNF.eval_eq_true_iff ..).mp wide r (List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.lt_of_not_ge short)⟩)
  · rintro ⟨a,all⟩
    have each := (CNF.eval_eq_true_iff ..).mp all
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr => each r (List.mem_filter.mp hr).1),
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => each r (List.mem_filter.mp hr).1)⟩

theorem direct_hall_sound {f : CNF Nat} {labels : ClassRelaxation.Labels} {cap : Nat} {b : Bool}
    (live : (binaryCore f).Satisfiable)
    (shape : ClassRelaxation.Shape (directGraph f,labels))
    (hit : ChoiceCapacity.Transversal.Deficit.HallProbe.solve cap (directGraph f,labels) = some b) :
    b = true ↔ f.Satisfiable :=
  (ChoiceCapacity.Transversal.Deficit.HallProbe.solve_exact shape hit).trans (direct_exact f live)


theorem direct_core_sound {f : CNF Nat} {labels : ClassRelaxation.Labels} {cap : Nat} {b : Bool}
    (live : (binaryCore f).Satisfiable)
    (shape : ClassRelaxation.Shape (directGraph f,labels))
    (hit : ChoiceCapacity.Transversal.Deficit.HallProbe.Induced.solveTrim cap (directGraph f,labels) = some b) :
    b = true ↔ f.Satisfiable := by
  rw [ChoiceCapacity.Transversal.Deficit.HallProbe.Induced.solveTrim_same shape,
    ← ChoiceCapacity.Transversal.Deficit.HallProbe.solve_same shape] at hit
  exact direct_hall_sound live shape hit

end CanonicalResidual.Coverage

#print axioms CanonicalResidual.Coverage.direct_exact

