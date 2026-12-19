import ResidualColourTerminalPadding
import ResidualColourSquareParityPaddingNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encName := encNat
abbrev encNames := encList encName
abbrev encEdge := encPair encName encName
abbrev encEdges := encList encEdge
abbrev encNetwork := encPair encNames encEdges

private abbrev N := encName
private abbrev V := encNames
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork

theorem name_poly : ComputableInPolyTime name N N :=
  binary_add' (binary_mul' (const (encOut := N) 4) id') (const (encOut := N) 6)

theorem cells_poly : ComputableInPolyTime cells N V := by
  let one := binary_add' name_poly (const (encOut := N) 1)
  let two := binary_add' name_poly (const (encOut := N) 2)
  let three := binary_add' name_poly (const (encOut := N) 3)
  exact cons' one (cons' two (cons' three (const (encOut := V) [])))

theorem old_names_poly : ComputableInPolyTime oldNames H V :=
  mapWithInput (f := fun (_ : Graph) v => name v) (fst V Es) (name_poly.comp (snd H N))

theorem bank_poly : ComputableInPolyTime bank H V := by
  let localBank := flatMapWithInput (f := fun (_ : Graph) v => cells v)
    (fst V Es) (cells_poly.comp (snd H N))
  exact listAppend' (const (encOut := V) spare) localBank

theorem old_edges_poly : ComputableInPolyTime oldEdges H Es := by
  let rename := (name_poly.comp (fst N N)).prod (name_poly.comp (snd N N))
  exact mapWithInput (f := fun (_ : Graph) (e : Edge) => (name e.1,name e.2)) (snd V Es) (rename.comp (snd H E))

private theorem hub_links_poly : ComputableInPolyTime (fun v : Nat => hubs.map (v,·)) N Es := by
  let row := fun x : Nat => (id' (encIn := N)).prod (const (encOut := N) x)
  exact cons' (row 0) (cons' (row 1) (cons' (row 2) (const (encOut := Es) [])))

theorem bank_edges_poly : ComputableInPolyTime bankEdges H Es :=
  flatMapWithInput (f := fun (_ : Graph) v => hubs.map (v,·)) bank_poly
    (hub_links_poly.comp (snd H N))

private theorem attachment_poly : ComputableInPolyTime (fun v : Nat => (cells v).map (name v,·)) N Es :=
  mapWithInput (f := fun v c => (name v,c)) cells_poly
    ((name_poly.comp (fst N N)).prod (snd N N))

theorem attach_edges_poly : ComputableInPolyTime attachEdges H Es :=
  flatMapWithInput (f := fun (_ : Graph) v => (cells v).map (name v,·))
    (fst V Es) (attachment_poly.comp (snd H N))

theorem pad_poly : ComputableInPolyTime pad H H :=
  (listAppend' (listAppend' (const (encOut := V) hubs) bank_poly) old_names_poly).prod
    (listAppend' (listAppend' old_edges_poly bank_edges_poly) attach_edges_poly)

end CanonicalResidual.ColourApexFold.TerminalPadding
