import ResidualSemanticSupportSplitRetagFamily

namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib Cslib.Logic.PL Cslib.Complexity Finset
open SinglePairPivot (rowCount)

private theorem excluded_literal {E : Type*} [DecidableEq E] {B : Finset E} {e : E}
    (used : e ∈ B) (c : Bool) (a : E → Bool) (bad : parityOn B a ≠ c) :
    ∃ r ∈ CNF.parityOnEq B c, (e,!a e) ∈ r := by
  have fail : ¬∀ r ∈ CNF.parityOnEq B c, r.eval a = true := by
    intro model
    exact bad ((CNF.eval_parityOnEq_eq_true_iff B c a).mp ((CNF.eval_eq_true_iff a _).mpr model))
  push Not at fail
  obtain ⟨r,hr,no⟩ := fail
  obtain ⟨y,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hr
  have agrees : a e = y e := by
    by_contra diff
    exact no ((Clause.eval_exclude_eq_true_iff B y a).mpr ⟨e,used,diff⟩)
  exact ⟨_,hr,Clause.mem_exclude.mpr ⟨used,by rw [agrees]⟩⟩

private theorem some_sign {E : Type*} [DecidableEq E] {B : Finset E} {e : E} (used : e ∈ B) (c : Bool) :
    ∃ b, ∃ r ∈ CNF.parityOnEq B c, (e,b) ∈ r := by
  let base : E → Bool := fun _ => false
  by_cases h : parityOn B base = c
  · let a := Function.update base e (!base e)
    have eq : parityOn B a = !c := (parityOn_update_not used base).trans (congrArg Bool.not h)
    have different : (!c) ≠ c := by cases c <;> decide
    exact ⟨!a e,excluded_literal used c a (eq.trans_ne different)⟩
  · exact ⟨!base e,excluded_literal used c base h⟩

private theorem every_sign {E : Type*} [DecidableEq E] {B : Finset E} {e d : E}
    (used : e ∈ B) (spare : d ∈ B) (distinct : e ≠ d) (c b : Bool) :
    ∃ r ∈ CNF.parityOnEq B c, (e,b) ∈ r := by
  let seed : E → Bool := fun _ => !b
  by_cases h : parityOn B seed = c
  · let a := Function.update seed d (!seed d)
    have eq : parityOn B a = !c := (parityOn_update_not spare seed).trans (congrArg Bool.not h)
    have different : (!c) ≠ c := by cases c <;> decide
    obtain ⟨r,hr,he⟩ := excluded_literal used c a (eq.trans_ne different)
    exact ⟨r,hr,by simpa [a,seed,Function.update_of_ne distinct] using he⟩
  · obtain ⟨r,hr,he⟩ := excluded_literal used c seed h
    exact ⟨r,hr,by simpa [seed] using he⟩

def TwoNonloops {V E : Type*} (ends : E → Sym2 V) : Prop :=
  ∃ e d, e ≠ d ∧ ¬(ends e).IsDiag ∧ ¬(ends d).IsDiag

theorem endpoint_with_spare {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (connected : (Multigraph.toSimpleGraph ends).Connected)
    (enough : 3 ≤ Fintype.card V ∨ TwoNonloops ends) {e : E} (nonloop : ¬(ends e).IsDiag) :
    ∃ v w, v ≠ w ∧ e ∈ Multigraph.incidence ends v ∧ e ∈ Multigraph.incidence ends w ∧
      ∃ d ∈ Multigraph.incidence ends w, d ≠ e := by
  obtain ⟨a,b,edge⟩ : ∃ a b, ends e = s(a,b) := by obtain ⟨a,b⟩ := ends e; exact ⟨a,b,rfl⟩
  have distinct : a ≠ b := by simpa [edge,Sym2.mk_isDiag_iff] using nonloop
  have one := (Multigraph.mem_incidence_of_ends_eq (v := a) edge).mpr ⟨Or.inl rfl,distinct⟩
  have two := (Multigraph.mem_incidence_of_ends_eq (v := b) edge).mpr ⟨Or.inr rfl,distinct⟩
  let cut : Finset V := {a,b}
  by_cases proper : cut ≠ univ
  · obtain ⟨d,hd⟩ := ((Multigraph.connected_toSimpleGraph_iff ends).mp connected).2 cut ⟨a,by simp [cut]⟩ proper
    obtain ⟨x,hx,y,hy,link⟩ := Multigraph.mem_edgeCut.mp hd
    have apart : x ≠ y := fun same => (mem_compl.mp hy) (same ▸ hx)
    have visit := (Multigraph.mem_incidence_of_ends_eq (v := x) link).mpr ⟨Or.inl rfl,apart⟩
    have different : d ≠ e := by
      intro eq
      have outside : y ∈ ends e := by rw [← eq,link]; exact Sym2.mem_mk_right _ _
      have belong : y ∈ cut := by
        rw [edge,Sym2.mem_iff] at outside
        simpa [cut] using outside
      exact mem_compl.mp hy belong
    have side : x = a ∨ x = b := by simpa [cut] using hx
    rcases side with ha | hb
    · exact ⟨b,a,distinct.symm,two,one,d,ha ▸ visit,different⟩
    · exact ⟨a,b,distinct,one,two,d,hb ▸ visit,different⟩
  · have all : cut = univ := not_not.mp proper
    have size : cut.card = 2 := card_pair_eq_two_iff.mpr distinct
    rw [all,card_univ] at size
    obtain ⟨d₁,d₂,ne,h₁,h₂⟩ := enough.resolve_left (by omega)
    have other : ∃ d, d ≠ e ∧ ¬(ends d).IsDiag := by
      by_cases eq : d₁ = e
      · exact ⟨d₂,eq ▸ ne.symm,h₂⟩
      · exact ⟨d₁,eq,h₁⟩
    obtain ⟨d,neD,notLoop⟩ := other
    obtain ⟨x,y,link⟩ : ∃ x y, ends d = s(x,y) := by obtain ⟨x,y⟩ := ends d; exact ⟨x,y,rfl⟩
    have apart : x ≠ y := by simpa [link,Sym2.mk_isDiag_iff] using notLoop
    have visit := (Multigraph.mem_incidence_of_ends_eq (v := x) link).mpr ⟨Or.inl rfl,apart⟩
    have inside : x ∈ cut := all ▸ mem_univ x
    have side : x = a ∨ x = b := by simpa [cut] using inside
    rcases side with ha | hb
    · exact ⟨b,a,distinct.symm,two,one,d,ha ▸ visit,neD⟩
    · exact ⟨a,b,distinct,one,two,d,hb ▸ visit,neD⟩

theorem tseitin_separated {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) (enough : 3 ≤ Fintype.card V ∨ TwoNonloops ends) :
    Separated ((CNF.tseitinFormula ends charge).relabel name) := by
  intro n hn
  rw [CNF.vars_relabel] at hn
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hn
  obtain ⟨row,inSource,b,hit⟩ := CNF.mem_vars.mp he
  obtain ⟨site,siteRow⟩ := CNF.mem_tseitinFormula.mp inSource
  obtain ⟨a,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq siteRow
  have incident := (Clause.mem_exclude.mp hit).1
  have nonloop := (Multigraph.mem_incidence.mp incident).2
  obtain ⟨v,w,different,here,there,d,spare,apart⟩ := endpoint_with_spare ends connected enough nonloop
  obtain ⟨sign,r,hr,atR⟩ := some_sign here (charge v)
  obtain ⟨q,hq,atQ⟩ := every_sign there spare apart.symm (charge w) sign
  let piece := fun x : V => (CNF.parityOnEq (Multigraph.incidence ends x) (charge x)).relabel name
  let test := fun row : Clause Nat => row.contains (name e,sign)
  have count (x : V) (r : Clause E) (hr : r ∈ CNF.parityOnEq (Multigraph.incidence ends x) (charge x))
      (atR : (e,sign) ∈ r) : 1 ≤ (piece x).countP test :=
    List.one_le_countP_iff.mpr ⟨r.relabel name,List.mem_map_of_mem hr,List.contains_iff_mem.mpr
      (List.mem_map_of_mem (f := Prod.map name id) atR)⟩
  have both : [v,w].Subperm (univ : Finset V).toList :=
    List.subperm_of_subset (by simp [different]) (fun _ _ => Finset.mem_toList.mpr (Finset.mem_univ _))
  obtain ⟨ls,perm,sub⟩ := both
  refine ⟨sign,?_⟩
  have picked : 2 ≤ ([v,w].flatMap piece).countP test := by
    have atV := count v r hr atR
    have atW := count w q hq atQ
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.countP_append]
    omega
  have larger := (sub.flatMap piece).countP_le (p := test)
  have same := (perm.flatMap_right piece).countP_eq test
  have total := picked.trans (same.symm ▸ larger)
  simpa only [rowCount,CNF.tseitinFormula,CNF.relabel,List.map_flatMap,piece,test] using total

private theorem tseitin_plain {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat) :
    ∀ r ∈ (CNF.tseitinFormula ends charge).relabel name, ∀ v : Nat,
      ¬((v,false) ∈ r ∧ (v,true) ∈ r) := by
  intro r used v both
  obtain ⟨row,inSource,rfl⟩ := List.mem_map.mp used
  obtain ⟨site,siteRow⟩ := CNF.mem_tseitinFormula.mp inSource
  obtain ⟨a,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq siteRow
  have reads (b : Bool) (h : (v,b) ∈ (Clause.exclude (Multigraph.incidence ends site) a).relabel name) :
      ∃ e, name e = v ∧ b = !a e := by
    obtain ⟨⟨e,sign⟩,he,eq⟩ := List.mem_map.mp h
    obtain ⟨hn,hs⟩ := Prod.mk.inj eq
    exact ⟨e,hn,hs.symm.trans (Clause.mem_exclude.mp he).2⟩
  obtain ⟨x,hx,sx⟩ := reads false both.1
  obtain ⟨y,hy,sy⟩ := reads true both.2
  have same := name.injective (hx.trans hy.symm)
  exact (by decide : false ≠ true) (sx.trans (same ▸ sy.symm))

theorem attempt_masked_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (edgeName : E ↪ Nat) (name : SplitName ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) (enough : 3 ≤ Fintype.card V ∨ TwoNonloops ends)
    {f : CNF Nat} (rel : SplitAlign.Scrambled f (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name)) :
    attempt f = some (!(parityOn univ charge)) := by
  let both : E ↪ Nat := ⟨fun e => name (.inl (edgeName e)),
    fun _ _ h => edgeName.injective (Sum.inl.inj (name.injective h))⟩
  have encoded : ((CNF.tseitinFormula ends charge).relabel edgeName).relabel (name ∘ Sum.inl) =
      (CNF.tseitinFormula ends charge).relabel both := by
    simp only [CNF.relabel,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro r _
    exact relabel_comp edgeName (name ∘ Sum.inl) r
  rw [attempt_separated rel (tseitin_separated ends charge edgeName connected enough)
    (tseitin_plain ends charge edgeName),encoded]
  simpa only [SplitDecode.attempt_roundtrip] using SplitDecode.attempt_tseitin ends charge both connected

theorem attempt_masked_expander (n : Nat) (three : 3 ≤ n) (charge : Fin n → Bool)
    (edgeName : (RotationMap.expander (Fin n)).edges ↪ Nat) (name : SplitName ↪ Nat) {f : CNF Nat}
    (rel : SplitAlign.Scrambled f (((CNF.tseitinFormula (RotationMap.expander (Fin n)).edgeEnds charge).relabel edgeName).to3CNF.relabel name)) :
    attempt f = some (!(parityOn univ charge)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let g := RotationMap.expander (Fin n)
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph g.edgeEnds).Connected := by
    rw [g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  exact attempt_masked_tseitin g.edgeEnds charge edgeName name connected (Or.inl (by simpa using three)) rel

private theorem split_without_aux (name : SplitName ↪ Nat) (s : CNF Nat)
    (small : ∀ r ∈ s, r.length ≤ 3) : s.to3CNF.relabel name = s.relabel (name ∘ Sum.inl) := by
  rw [← encoded_formula,encoded]
  have rows : s.zipIdx.flatMap (fun p => coded name p.2 p.1) = s.zipIdx.flatMap (fun p => [base name p.1]) := by
    apply List.flatMap_congr
    rintro ⟨r,i⟩ used
    have inSource := List.mem_map_of_mem (f := Prod.fst) used
    rw [List.zipIdx_map_fst] at inSource
    have fits := small r inSource
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [List.length_cons] at fits; omega
  rw [rows,← List.map_eq_flatMap]
  calc
    _ = (s.zipIdx.map Prod.fst).map (base name) := by rw [List.map_map]; rfl
    _ = _ := by rw [List.zipIdx_map_fst]; rfl

private theorem small_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat) (few : ¬TwoNonloops ends) :
    ∀ r ∈ (CNF.tseitinFormula ends charge).relabel name, r.length ≤ 3 := by
  intro r used
  obtain ⟨old,hOld,rfl⟩ := List.mem_map.mp used
  rw [Clause.length_relabel]
  apply CNF.length_le_of_mem_tseitinFormula (ends := ends) (χ := charge) _ hOld
  intro site
  have small : (Multigraph.incidence ends site).card ≤ 1 := by
    by_contra h
    obtain ⟨e,he,d,hd,ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge h)
    exact few ⟨e,d,ne,(Multigraph.mem_incidence.mp he).2,(Multigraph.mem_incidence.mp hd).2⟩
  omega

def combined (f : CNF Nat) : Option Bool :=
  match attempt f with
  | some b => some b
  | none => ParityCatalog.attempt f

theorem combined_sound {f : CNF Nat} {b : Bool} (h : combined f = some b) : b = true ↔ f.Satisfiable := by
  cases run : attempt f with
  | none => exact ParityCatalog.attempt_sound (by simpa [combined,run] using h)
  | some a => exact attempt_sound (run.trans (by simpa [combined,run] using h))

open Turing.MultiTapeTM ComputableInPolyTime in
theorem combined_poly : ComputableInPolyTime combined encCNF (encOption encBool) := by
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly ParityCatalog.attempt_poly
    ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq fun f => by cases h : attempt f <;> simp [combined,h]

theorem combined_masked_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (edgeName : E ↪ Nat) (name : SplitName ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected)
    {f : CNF Nat} (rel : SplitAlign.Scrambled f (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name)) :
    combined f = some (!(parityOn univ charge)) := by
  by_cases enough : 3 ≤ Fintype.card V ∨ TwoNonloops ends
  · simp [combined,attempt_masked_tseitin ends charge edgeName name connected enough rel]
  · have few : ¬TwoNonloops ends := fun links => enough (Or.inr links)
    have exactSource := split_without_aux name _ (small_tseitin ends charge edgeName few)
    rw [exactSource] at rel
    let both : E ↪ Nat := ⟨fun e => name (.inl (edgeName e)),fun _ _ h => edgeName.injective (Sum.inl.inj (name.injective h))⟩
    have same : ((CNF.tseitinFormula ends charge).relabel edgeName).relabel (name ∘ Sum.inl) =
        (CNF.tseitinFormula ends charge).relabel both := by
      simp only [CNF.relabel,List.map_map,Function.comp_def]
      exact List.map_congr_left fun r _ => relabel_comp edgeName (name ∘ Sum.inl) r
    rw [same] at rel
    have pure : ParityCatalog.attempt f = some (!(parityOn univ charge)) := by
      have back : ParityCatalog.RowsInto ((CNF.tseitinFormula ends charge).relabel both) f := by
        intro r hr
        obtain ⟨q,hq,perm⟩ := scrambled_row rel hr
        exact ⟨q,hq,perm.symm⟩
      rw [ParityCatalog.attempt_row_permutations (fun _ h => scrambled_row_forward rel h) back]
      simpa only [SplitDecode.attempt_roundtrip] using SplitDecode.attempt_tseitin ends charge both connected
    cases run : attempt f with
    | none => simpa [combined,run] using pure
    | some b =>
      have bits := (attempt_sound run).trans (ParityCatalog.attempt_sound pure).symm
      have equal : b = !(parityOn univ charge) := Bool.eq_iff_iff.mpr bits
      simp [combined,run,equal]

theorem combined_masked_expander (n : Nat) (two : 2 ≤ n) (charge : Fin n → Bool)
    (edgeName : (RotationMap.expander (Fin n)).edges ↪ Nat) (name : SplitName ↪ Nat) {f : CNF Nat}
    (rel : SplitAlign.Scrambled f (((CNF.tseitinFormula (RotationMap.expander (Fin n)).edgeEnds charge).relabel edgeName).to3CNF.relabel name)) :
    combined f = some (!(parityOn univ charge)) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr two
  let g := RotationMap.expander (Fin n)
  have lower : (1:ℝ)/6000 ≤ g.edgeExpansion := RotationMap.le_edgeExpansion_expander (Fin n)
  have connected : (Multigraph.toSimpleGraph g.edgeEnds).Connected := by
    rw [g.toSimpleGraph_edgeEnds]
    exact g.connected_toSimpleGraph_of_edgeExpansion_pos (lt_of_lt_of_le (by norm_num) lower)
  exact combined_masked_tseitin g.edgeEnds charge edgeName name connected rel

private def singleEdgeControl : CNF Nat := [[(10,false)],[(10,true)]]

theorem single_edge_control : attempt singleEdgeControl = none ∧ combined singleEdgeControl = some false := by
  decide

end CanonicalResidual.SemanticSupport.SplitRetag
