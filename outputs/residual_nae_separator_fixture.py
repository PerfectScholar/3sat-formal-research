from itertools import combinations, count, product


def boundary_relation(edges, boundary=(1, 2)):
    vertices = sorted(set(boundary).union(*edges))
    relation = set()
    for bits in product((False, True), repeat=len(vertices)):
        colour = dict(zip(vertices, bits))
        if all(len({colour[v] for v in edge}) == 2 for edge in edges):
            relation.add(tuple(colour[v] for v in boundary))
    return relation


def shadow_components(edges, boundary):
    remaining = set().union(*edges) - boundary
    rows = [edge - boundary for edge in edges]
    components = []
    while remaining:
        component = {min(remaining)}
        while True:
            extended = component.union(*(row for row in rows if row & component))
            if extended == component:
                break
            component = extended
        components.append(component)
        remaining -= component
    return components


def equality_gadget():
    equality = [
        {1, 4, 5}, {1, 6, 7}, {2, 4, 6}, {2, 5, 7}, {3, 4, 7}, {3, 5, 6}
    ]
    equal = {(False, False), (True, True)}
    assert boundary_relation(equality) == equal
    for edge in equality.copy():
        candidate = [other for other in equality if other != edge]
        if boundary_relation(candidate) == equal:
            equality = candidate
    return equality


def check_two_name_cut(equality):
    equal = {(False, False), (True, True)}
    unequal = {(False, True), (True, False)}

    rename = {v: (1 if v == 1 else v + 7) for v in set().union(*equality)}
    inequality = [{rename[v] for v in edge} for edge in equality]
    inequality.append({1, 2, rename[2]})
    assert boundary_relation(inequality) == unequal

    edges = equality + inequality
    assert boundary_relation(edges) == set()
    assert all(boundary_relation(edges[:i] + edges[i + 1 :]) for i in range(len(edges)))
    vertices = set().union(*edges)
    assert all(len(shadow_components(edges, {v})) == 1 for v in sorted(vertices))
    sides = shadow_components(edges, {1, 2})
    assert len(sides) == 2 and all(2 * len(side) <= len(vertices) for side in sides)
    relations = [boundary_relation([edge for edge in edges if edge & side]) for side in sides]
    assert relations == [equal, unequal]
    print(f"{len(edges)} edges, {len(vertices)} vertices, side sizes {[len(side) for side in sides]}")
    print(f"Boundary relations {sorted(relations[0])} and {sorted(relations[1])}")
    print("All single-edge deletions are colourable and all singleton cuts leave one component.")


def check_three_name_cuts(equality):
    boundary = (1, 2, 3)
    boundary_set = set(boundary)
    fresh = count(4)
    phases = {bits for bits in product((False, True), repeat=3) if bits[0]}

    def exclusion(pivot, flip):
        rename = {v: (pivot if v == 1 else next(fresh)) for v in sorted(set().union(*equality))}
        patch = [{rename[v] for v in edge} for edge in equality]
        proxy = rename[2]
        if flip:
            inverted = next(fresh)
            patch.append({pivot, proxy, inverted})
            proxy = inverted
        patch.append((boundary_set - {pivot}) | {proxy})
        return patch

    equal_patch = exclusion(1, False)
    outlier_patches = [exclusion(pivot, True) for pivot in boundary]
    for groups in ([equal_patch, *outlier_patches], [[boundary_set], *outlier_patches]):
        relations = [boundary_relation(part, boundary) & phases for part in groups]
        missing = [phases - relation for relation in relations]
        assert all(len(refused) == 1 for refused in missing)
        assert set.union(*missing) == phases
        assert not set.intersection(*relations)

        all_edges = [edge for part in groups for edge in part]
        interiors = [set().union(*part) - boundary_set for part in groups]
        components = shadow_components(all_edges, boundary_set)
        assert {frozenset(side) for side in components} == {
            frozenset(side) for side in interiors if side
        }
        vertices = set().union(*all_edges)
        assert all(2 * len(side) <= len(vertices) for side in components)
        for width in (1, 2):
            for cut in combinations(sorted(vertices), width):
                assert any(2 * len(side) > len(vertices) for side in shadow_components(all_edges, set(cut)))
        for index, part in enumerate(groups):
            other_relations = relations[:index] + relations[index + 1 :]
            for i in range(len(part)):
                relaxed = boundary_relation(part[:i] + part[i + 1 :], boundary) & phases
                assert relaxed.intersection(*other_relations) == missing[index]

        allowed = boundary_relation([edge for edge in all_edges if edge <= boundary_set], boundary) & phases
        assert len(components) == len(allowed)
        print(f"Minimum balanced cut width is three, with {len(components)} components and {len(allowed)} legal phases at the displayed cut.")


if __name__ == "__main__":
    equality = equality_gadget()
    check_two_name_cut(equality)
    check_three_name_cuts(equality)
