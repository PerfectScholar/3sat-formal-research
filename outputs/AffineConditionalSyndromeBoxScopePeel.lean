import AffineConditionalSyndromeBoxScopeNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope

open Cslib Cslib.Logic.PL Cslib.Complexity
open SupportPeel (Rows Row erase scope Model)
open MatchedFibre (Shift)
open Turing.MultiTapeTM ComputableInPolyTime

theorem accepts_exact {s : List Nat} {rs : Rows} (short : s.length ≤ 3) (unique : s.Nodup)
    (rowIds : (rs.map Prod.snd).Nodup) :
    accepts s rs = true ↔ ∀ d : Shift, ∃ a, Local s rs d a := by
  simpa [accepts,short] using (no_cover_iff (rs := rs) short unique rowIds)

theorem charge_implies_accepts {s : List Nat} {rs : Rows} (unique : s.Nodup)
    (rowIds : (rs.map Prod.snd).Nodup) (good : SupportPeel.eligible s rs = true) :
    accepts s rs = true := by
  have short := of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
  exact (accepts_exact short unique rowIds).mpr (SupportPeel.scope_assignment unique good)

theorem extend_model {s : List Nat} {rs : Rows} {d : Shift} {a : Nat → Bool}
    (localModel : ∃ b, Local s rs d b) (outsideModel : Model d (erase s rs) a) :
    ∃ b, (∀ v ∉ s, b v = a v) ∧ Model d rs b := by
  obtain ⟨inside,solves⟩ := localModel
  let b (v : Nat) := if v ∈ s then inside v else a v
  refine ⟨b,fun v outside => ite_eq_right outside,fun r hr => ?_⟩
  by_cases empty : SupportPeel.pins s r.1 = []
  · have kept : r ∈ erase s rs := List.mem_filter.mpr ⟨hr,by simp [empty]⟩
    obtain ⟨l,k,hl,pass⟩ := outsideModel r kept
    have away : l.1 ∉ s := by
      intro onScope
      have listed := List.mem_iff_getElem?.mpr ⟨k,List.mk_mem_zipIdx_iff_getElem?.mp hl⟩
      have inside : l.1 ∈ SupportPeel.pins s r.1 := List.mem_filter.mpr
        ⟨onScope,List.contains_iff_mem.mpr (List.mem_map_of_mem listed)⟩
      simp [empty] at inside
    exact ⟨l,k,hl,by simpa [b,away] using pass⟩
  · obtain ⟨l,k,hl,within,pass⟩ := solves r hr empty
    exact ⟨l,k,hl,by simpa [b,within] using pass⟩

theorem erase_exact {s : List Nat} {rs : Rows} (unique : s.Nodup) (yes : accepts s rs = true) (d : Shift) :
    (∃ a, Model d (erase s rs) a) ↔ ∃ a, Model d rs a := by
  obtain ⟨short,good⟩ := Bool.and_eq_true_iff.mp yes
  have nocover : BoxCover.covers (profiles s rs) = false := by simpa using good
  constructor
  · rintro ⟨a,outside⟩
    obtain ⟨b,_,valid⟩ := extend_model (no_cover_local (of_decide_eq_true short) unique nocover d) outside
    exact ⟨b,valid⟩
  · rintro ⟨a,solves⟩
    exact ⟨a,fun r hr => solves r (List.mem_filter.mp hr).1⟩

def candidate (rs : Rows) (r : Row) : Bool :=
  !(scope r.1).isEmpty && accepts (scope r.1) rs

def select (rs : Rows) : Option Row := rs.find? (candidate rs)

def step (rs : Rows) : Rows :=
  (select rs).elim rs fun r => erase (scope r.1) rs

theorem step_sublist (rs : Rows) : (step rs).Sublist rs := by
  cases hs : select rs <;> simp only [step,hs,Option.elim_none,Option.elim_some]
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem step_model (rs : Rows) (d : Shift) : (∃ a, Model d (step rs) a) ↔ ∃ a, Model d rs a := by
  cases hs : select rs with
  | none => simp [step,hs]
  | some r =>
    have good : candidate rs r = true := List.find?_some (p := candidate rs) hs
    simpa only [step,hs,Option.elim_some] using
      (erase_exact (s := scope r.1) (List.nodup_dedup _) (Bool.and_eq_true_iff.mp good).2 d)

def close (rs : Rows) : Rows := step^[rs.length] rs

theorem close_sublist (rs : Rows) : (close rs).Sublist rs := by
  have kept (n : Nat) : (step^[n] rs).Sublist rs := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist _).trans ih
  exact kept _

theorem close_model (rs : Rows) (d : Shift) : (∃ a, Model d (close rs) a) ↔ ∃ a, Model d rs a := by
  have answer (n : Nat) : (∃ a, Model d (step^[n] rs) a) ↔ ∃ a, Model d rs a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_model,ih]
  exact answer _

theorem close_syndrome_exact (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) (d : Shift) :
    (fun i => d (MatchedFibre.keyAt f i)) ∈ choices (Occurrence.marks f).length
      (Occurrence.variableBlocks f ++ Occurrence.clauseBlocks f) ↔
      ∃ a, Model d (close f.zipIdx) a :=
  (SupportPeel.syndrome_model f width d).trans (close_model f.zipIdx d).symm

def remaining (f : CNF Nat) : CNF Nat := (close f.zipIdx).map Prod.fst

theorem remaining_sublist (f : CNF Nat) : (remaining f).Sublist f := by
  simpa only [remaining,List.zipIdx_map_fst] using (close_sublist f.zipIdx).map Prod.fst

theorem remaining_sat (f : CNF Nat) : (remaining f).Satisfiable ↔ f.Satisfiable := by
  rw [remaining,← SupportPeel.zero_model,close_model,SupportPeel.zero_model,List.zipIdx_map_fst]

private abbrev U := encUnary
private abbrev N := encNat
private abbrev L := encPair N encBool
private abbrev S := encList N
private abbrev R := encList L
private abbrev E := encPair R U
private abbrev ES := encList E
private abbrev C := encCNF
private abbrev O := encOption encBool

private theorem erase_poly : ComputableInPolyTime (fun p : List Nat × Rows => erase p.1 p.2) (encPair S ES) ES := by
  let Q := encPair S ES
  let cut := SupportPeel.pins_poly.comp ((fst Q E).fst'.prod (snd Q E).fst')
  exact filterWithInput (snd S ES) ((listIsEmpty' N).comp cut)

private theorem candidate_poly : ComputableInPolyTime (fun p : Rows × Row => candidate p.1 p.2)
    (encPair ES E) encBool := by
  let names := SupportPeel.scope_poly.comp (snd ES E).fst'
  exact bool_and' (bool_not.comp ((listIsEmpty' N).comp names))
    (accepts_poly.comp (names.prod (fst ES E)))

theorem step_poly : ComputableInPolyTime step ES ES := by
  let found := findWithInput (test := candidate) id' candidate_poly
  let value := SupportPeel.scope_poly.comp (snd ES E).fst'
  exact optionElimWithInput (body := fun (rs : Rows) (r : Row) => erase (scope r.1) rs)
    found id' (erase_poly.comp (value.prod (fst ES E)))

theorem close_poly : ComputableInPolyTime close ES ES :=
  (iterate_spec (length_list E) id' step_poly (fun rs _ out => out.Sublist rs)
    (fun _ => List.Sublist.refl _) (fun _ _ out _ h => (step_sublist out).trans h)
    (size := fun rs => (ES rs).length) PolyBounded.self
    (fun _ _ _ _ h => length_encList_sublist E h)).1

theorem remaining_poly : ComputableInPolyTime remaining C C :=
  (map (fst R U)).comp (close_poly.comp (zipIdx R))

private def widthTest (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

private theorem widthTest_exact (f : CNF Nat) : widthTest f = true ↔ ∀ r ∈ f, r.length ≤ 3 := by
  simp [widthTest,List.all_eq_true]

private theorem widthTest_poly : ComputableInPolyTime widthTest C encBool :=
  allWithInput id' ((unary_le' (length_list L) (const 3)).comp (snd C R))

private theorem threeSAT_equiv {f : CNF Nat} (wide : widthTest f = true) :
    remaining f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  have width := (widthTest_exact f).mp wide
  change ((∀ r ∈ remaining f, r.length ≤ 3) ∧ (remaining f).Satisfiable) ↔
    ((∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable)
  rw [remaining_sat]
  exact ⟨fun h => ⟨width,h.2⟩,fun h => ⟨fun r hr => width r ((remaining_sublist f).subset hr),h.2⟩⟩

def probe (f : CNF Nat) : Option Bool :=
  if widthTest f then (SupportPeel.probe (remaining f)).orElse (fun _ => SupportPeel.probe f)
    else some false

theorem probe_exact {f : CNF Nat} {b : Bool} (hit : probe f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases wide : widthTest f with
  | false =>
    simp [probe,wide] at hit
    subst b
    constructor
    · intro impossible
      cases impossible
    · intro hf
      have yes := (widthTest_exact f).mpr hf.1
      simp [wide] at yes
  | true =>
    cases first : SupportPeel.probe (remaining f) with
    | none => exact SupportPeel.probe_exact (by simpa [probe,wide,first] using hit)
    | some v =>
      have out : SupportPeel.probe (remaining f) = some b := by simpa [probe,wide,first] using hit
      exact (SupportPeel.probe_exact out).trans (threeSAT_equiv wide)

theorem probe_poly : ComputableInPolyTime probe C O := by
  have first := SupportPeel.probe_poly.comp remaining_poly
  have both := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    first SupportPeel.probe_poly ((optionSome encBool).comp (snd C encBool))
  apply (widthTest_poly.ite both (const (some false))).of_enc_eq
  intro f
  cases wide : widthTest f <;> cases hit : SupportPeel.probe (remaining f) <;>
    simp [probe,wide,hit]

theorem P_eq_NP_if_box_probe_total (total : ∀ f, ∃ b, probe f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probe f).getD false)
    (optionGetDWithInput probe_poly (const false)) _ enc
  intro f
  obtain ⟨b,out⟩ := total f
  simpa only [out,Option.getD_some] using (probe_exact out)

end BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope
