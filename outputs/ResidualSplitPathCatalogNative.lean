import ResidualSplitPathCatalog

namespace CanonicalResidual.SemanticSupport.SplitPath

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedInputResolution (join opposite without)

set_option maxRecDepth 9000
set_option maxHeartbeats 1700000

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encPair N R
private abbrev J := encList E
private abbrev F := encPair V J
private abbrev P := encPair U F
private abbrev W := encPair R R
private abbrev S := encPair F W
private abbrev I := encPair P R

private theorem candidates_poly : ComputableInPolyTime candidates C V :=
  filterWithInput (CNF.computableInPolyTime_distinctVars N) SplitRetag.marked_poly

private theorem negative_poly : ComputableInPolyTime negative (encPair C N) R := by
  let p := encPair C N
  let row := snd p R
  let lit := (fst p R).snd'.prod (const (encOut := B) false)
  have matchRow := contains row lit
  have hit := findWithInput (test := fun (q : CNF Nat × Nat) r => r.contains (q.2,false))
    (fst C N) matchRow
  have read := optionElimWithInput (body := fun (_ : CNF Nat × Nat) r => r)
    hit (const []) (snd p R)
  exact read.of_enc_eq (fun q => by
    cases h : q.1.find? (fun r => r.contains (q.2,false)) <;> simp only [negative,h] <;> rfl)

private theorem index_poly : ComputableInPolyTime index (encPair C V) J := by
  let p := encPair C V
  let v := snd p N
  let args := (fst p N).fst'.prod v
  exact mapWithInput (f := fun (q : CNF Nat × List Nat) x => (x,negative (q.1,x)))
    (snd C V) (v.prod (negative_poly.comp args))

theorem prepare_poly : ComputableInPolyTime prepare C F := by
  let p := encPair C V
  exact ((snd C V).prod index_poly).comp (id'.prod candidates_poly)

theorem plan_poly : ComputableInPolyTime plan C P :=
  (((length_list N).comp (fst V J)).prod id').comp prepare_poly

private theorem outgoing_poly : ComputableInPolyTime outgoing (encPair F R) (encOption L) := by
  let p := encPair F R
  let names := (fst p L).fst'.fst'
  let lit := snd p L
  have check := bool_and' lit.snd' (contains names lit.fst')
  exact findWithInput (test := fun (q : Frame × Clause Nat) l => eligible (q.1.1,l))
    (snd F R) check

private theorem partner_poly : ComputableInPolyTime partner (encPair F L) R := by
  let p := encPair F L
  let entry := snd p E
  let key := (fst p E).snd'.fst'
  have test := beq entry.fst' key
  have found := findWithInput (test := fun q e => e.1 == q.2.1) (fst F L).snd' test
  have retrieve := optionElimWithInput (body := fun (_ : Frame × Literal Nat) e => e.2)
    found (const []) entry.snd'
  exact retrieve.of_enc_eq (fun q => by cases h : q.1.2.find? (fun e => e.1 == q.2.1) <;> simp [partner,h])

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem without_poly : ComputableInPolyTime (fun p : Literal Nat × Clause Nat => without p.1 p.2)
    (encPair L R) R := by
  let p := encPair L R
  have cmp := bool_not.comp (beq (snd p L) (fst p L).fst')
  exact filterWithInput (snd L R) cmp

private theorem join_poly : ComputableInPolyTime (fun p : (Clause Nat × Clause Nat) × Literal Nat =>
    join p.1.1 p.1.2 p.2) (encPair W L) R := by
  let old := fst W L
  let lit := snd W L
  exact listAppend' (without_poly.comp (lit.prod old.fst'))
    (without_poly.comp ((opposite_poly.comp lit).prod old.snd'))

private theorem splice_poly : ComputableInPolyTime splice (encPair S L) S := by
  let st := fst S L
  let lit := snd S L
  let line := fst (encPair S L) R
  let next := snd (encPair S L) R
  let frame := line.fst'.fst'
  let old := line.fst'.snd'.snd'
  let phase := line.snd'
  let go := bool_and' (contains old phase) (contains next (opposite_poly.comp phase))
  let appended := join_poly.comp ((old.prod next).prod phase)
  let takeStep := frame.prod (next.prod appended)
  have run := (go.ite takeStep line.fst').comp (id'.prod (partner_poly.comp (st.fst'.prod lit)))
  apply run.of_enc_eq
  intro p
  unfold splice
  rfl

theorem step_poly : ComputableInPolyTime step S S := by
  let check := outgoing_poly.comp ((fst F W).prod (snd F W).fst')
  exact optionElimWithInput (body := fun s l => splice (s,l)) check id' splice_poly

private theorem partner_bits (frame : Frame) (l : Literal Nat) :
    (R (partner (frame,l))).length ≤ (F frame).length := by
  have listBits (r : Clause Nat) (hr : ∃ n, (n,r) ∈ frame.2) : (R r).length ≤ (F frame).length := by
    obtain ⟨n,hn⟩ := hr
    have atEntry := length_le_encList_of_mem E hn
    rw [length_encPair] at atEntry ⊢
    change 2*(N n).length+1+(R r).length ≤ (J frame.2).length at atEntry
    change (R r).length ≤ 2*(V frame.1).length+1+(J frame.2).length
    omega
  unfold partner
  cases found : frame.2.find? (fun e => e.1 == l.1) with
  | none =>
    change 0 ≤ (F frame).length
    omega
  | some e =>
    exact listBits e.2 ⟨e.1,List.mem_of_find?_eq_some found⟩

private theorem join_bits (r q : Clause Nat) (l : Literal Nat) :
    (R (join r q l)).length ≤ (R r).length + (R q).length := by
  unfold join
  rw [encList_append,List.length_append]
  exact Nat.add_le_add (length_encList_sublist L List.filter_sublist)
    (length_encList_sublist L List.filter_sublist)

private theorem step_bits (s : State) :
    (R (step s).2.1).length ≤ max (R s.2.1).length (F s.1).length ∧
    (R (step s).2.2).length ≤ (R s.2.2).length + (F s.1).length := by
  unfold step
  cases outgoing (s.1,s.2.1) with
  | none => exact ⟨le_max_left ..,Nat.le_add_right _ _⟩
  | some l =>
    simp only [Option.elim_some]
    unfold splice
    dsimp only
    split
    · exact ⟨(partner_bits _ _).trans (le_max_right ..),
        (join_bits ..).trans (Nat.add_le_add_left (partner_bits _ _) _)⟩
    · exact ⟨le_max_left ..,Nat.le_add_right _ _⟩

private def start (p : Plan × Clause Nat) : State := (p.1.2,p.2,p.2)

private theorem storage (p : Plan × Clause Nat) (n : Nat) (within : n ≤ p.1.1) :
    (S (step^[n] (start p))).length ≤ ((I p).length+6)^2 := by
  let bits := (I p).length
  have caps : (F p.1.2).length ≤ bits ∧ (R p.2).length ≤ bits ∧ p.1.1 ≤ bits := by
    have outer : (P p.1).length = 2*(U p.1.1).length+1+(F p.1.2).length := length_encPair p.1
    have whole : (I p).length = 2*(P p.1).length+1+(R p.2).length := length_encPair p
    simp only [U,encUnary_apply,List.length_replicate] at outer
    change bits = 2*(P p.1).length+1+(R p.2).length at whole
    omega
  have stateFacts (k : Nat) :
      let s := step^[k] (start p)
      s.1 = p.1.2 ∧ (R s.2.1).length ≤ bits ∧ (R s.2.2).length ≤ (k+1)*bits := by
    induction k with
    | zero => exact ⟨rfl,caps.2.1,by simpa [start] using caps.2.1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let prev := step^[k] (start p)
      change prev.1 = p.1.2 ∧ (R prev.2.1).length ≤ bits ∧ (R prev.2.2).length ≤ (k+1)*bits at ih
      have frame := (step_frame prev).trans ih.1
      have cap : (F prev.1).length ≤ bits := ih.1 ▸ caps.1
      have more := step_bits prev
      exact ⟨frame,more.1.trans (max_le ih.2.1 cap),
        more.2.trans (by rw [Nat.succ_mul]; exact Nat.add_le_add ih.2.2 cap)⟩
  let s := step^[n] (start p)
  have hs := stateFacts n
  have frame : (F s.1).length ≤ bits := by
    have original : s.1 = p.1.2 := hs.1
    rw [original]
    exact caps.1
  have current : (R s.2.1).length ≤ bits := hs.2.1
  have right : (R s.2.2).length ≤ (bits+1)*bits :=
    hs.2.2.trans (Nat.mul_le_mul_right bits (Nat.add_le_add_right (within.trans caps.2.2) 1))
  have outer : (S s).length = 2*(F s.1).length+1+(W s.2).length := length_encPair s
  have inner : (W s.2).length = 2*(R s.2.1).length+1+(R s.2.2).length := length_encPair s.2
  change (S s).length ≤ (bits+6)^2
  rw [outer,inner]
  calc
    _ ≤ 2*bits+1+(2*bits+1+(bits+1)*bits) := by omega
    _ ≤ _ := by nlinarith

theorem follow_poly : ComputableInPolyTime follow I R := by
  let raw := snd P R
  have init : ComputableInPolyTime start I S := (fst P R).snd'.prod (raw.prod raw)
  have limit : PolyBounded (fun p : Plan × Clause Nat => (I p).length)
      (fun p : Plan × Clause Nat => ((I p).length+6)^2) := (PolyBounded.self.add (.const 6)).pow 2
  have run := ComputableInPolyTime.iterate (fst P R).fst' init step_poly limit
    (fun p n hn => storage p n hn)
  exact (snd F W).snd'.comp run

theorem additions_poly : ComputableInPolyTime additions C C :=
  mapWith follow_poly plan_poly id'

theorem materialize_poly : ComputableInPolyTime materialize C C :=
  listAppend' id' additions_poly

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  ParityCatalog.attempt_poly.comp materialize_poly

end CanonicalResidual.SemanticSupport.SplitPath
