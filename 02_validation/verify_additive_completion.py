#!/usr/bin/env python3
"""Exact finite audit of R04's additive cubic completion, N=N0+2**g.

Uses only Python's standard library, integers, and fractions.Fraction.
Every base perfect matching and every odd cut row is enumerated. The
radial outer-scale inequalities use the retained rows |S|<=n/2.
The parameter sweep checks real-power inequalities by equivalent integer
powers and does not construct its large hosts. This finite audit is not
an asymptotic proof, a Lean certificate, or a shifted-PSD-rank verification.
"""
from __future__ import annotations
from collections import deque
from fractions import Fraction
from pathlib import Path
import argparse
import json
import random


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def edge(u, v):
    require(u != v, "A loop was requested")
    return (u, v) if u < v else (v, u)


def adjacency(order, edges):
    adj = [set() for _ in range(order)]
    for u, v in edges:
        require(0 <= u < v < order, "Invalid canonical edge")
        adj[u].add(v)
        adj[v].add(u)
    return adj


def ball(adj, start, radius, ignored=None):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        if distance[u] == radius:
            continue
        for v in adj[u]:
            if ignored is not None and edge(u, v) == ignored:
                continue
            if v not in distance:
                distance[v] = distance[u] + 1
                queue.append(v)
    return distance


def girth(adj):
    """Independent all-root breadth-first search for the exact girth."""
    best = None
    for root in range(len(adj)):
        distance, parent = [-1] * len(adj), [-1] * len(adj)
        distance[root] = 0
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if distance[v] < 0:
                    distance[v], parent[v] = distance[u] + 1, u
                    queue.append(v)
                elif parent[u] != v and parent[v] != u:
                    candidate = distance[u] + distance[v] + 1
                    best = candidate if best is None else min(best, candidate)
    return best


def connected_without(adj, removed=None):
    start = next((v for v in range(len(adj)) if v != removed), None)
    if start is None:
        return True
    seen, queue = {start}, deque([start])
    while queue:
        u = queue.popleft()
        for v in adj[u]:
            if v != removed and v not in seen:
                seen.add(v)
                queue.append(v)
    return len(seen) == len(adj) - (removed is not None)


def connectivity_and_articulations(adj):
    """Iterative Tarjan DFS, independent of the protected-subgraph argument."""
    discovery, low = [-1] * len(adj), [-1] * len(adj)
    parent, children = [-1] * len(adj), [0] * len(adj)
    points, clock, components = set(), 0, 0
    for root in range(len(adj)):
        if discovery[root] >= 0:
            continue
        components += 1
        discovery[root] = low[root] = clock
        clock += 1
        stack = [(root, iter(sorted(adj[root])))]
        while stack:
            u, neighbors = stack[-1]
            try:
                v = next(neighbors)
            except StopIteration:
                stack.pop()
                p = parent[u]
                if p == -1:
                    if children[u] > 1:
                        points.add(u)
                else:
                    low[p] = min(low[p], low[u])
                    if parent[p] != -1 and low[u] >= discovery[p]:
                        points.add(p)
                continue
            if discovery[v] == -1:
                parent[v], children[u] = u, children[u] + 1
                discovery[v] = low[v] = clock
                clock += 1
                stack.append((v, iter(sorted(adj[v]))))
            elif v != parent[u]:
                low[u] = min(low[u], discovery[v])
    return components, points


def perfect_matchings(vertices):
    if not vertices:
        yield ()
        return
    u = vertices[0]
    for i in range(1, len(vertices)):
        v = vertices[i]
        remaining = vertices[1:i] + vertices[i + 1:]
        for matching in perfect_matchings(remaining):
            yield ((u, v),) + matching


def selector_parameters(n, g):
    require(n >= 4 and n % 2 == 0 and g >= 4, "Invalid selector parameters")
    t = max(1, (g + 2) // 6)
    length = 2 * t * (n - 2) + 1
    return t, length, n * length


def build_selector(n, g):
    t, length, order = selector_parameters(n, g)
    ports, edges = {}, set()
    for u in range(n):
        for j in range(length - 1):
            edges.add(edge(u * length + j, u * length + j + 1))
        for rank, v in enumerate(w for w in range(n) if w != u):
            ports[u, v] = u * length + 2 * t * rank
    for u in range(n):
        for v in range(u + 1, n):
            edges.add(edge(ports[u, v], ports[v, u]))
    adj = adjacency(order, edges)
    deficient = [v for v in range(order) if len(adj[v]) == 2]
    require(all(len(a) in (2, 3) for a in adj), "Invalid selector degree")
    require(len(deficient) == order - n * (n - 3), "Incorrect core deficiency")
    require(len(deficient) >= 2 and len(deficient) % 2 == 0, "Core deficiency parity")
    require(connected_without(adj), "Core disconnected")
    require(all(connected_without(adj, v) for v in range(order)), "Core articulation")
    measured = girth(adj)
    require(measured == 6 * t + 3 and measured >= g, "Unexpected core girth")
    return {"n": n, "g": g, "t": t, "length": length, "core_order": order,
            "core": edges, "ports": ports, "deficient": deficient, "core_girth": measured}


def complete_selector(n, g):
    data = build_selector(n, g)
    N0, m = data["core_order"], 2 ** g
    N = N0 + m
    p, q = N0, N0 + m // 2
    u, v = data["deficient"][:2]
    cycle = {edge(N0 + j, N0 + (j + 1) % m) for j in range(m)}
    connectors = {edge(u, p), edge(v, q)}
    fixed = {edge(N0 + j, N0 + j + 1) for j in range(0, m, 2)}
    protected = frozenset(data["core"] | cycle | connectors)
    current, partner = set(protected), {}
    adj = adjacency(N, current)
    protected_degrees = list(map(len, adj))
    require(connectivity_and_articulations(adj) == (1, set()),
            "Protected graph is not 2-connected")
    protected_girth = girth(adj)
    require(protected_girth >= g, "Protected graph has a short cycle")
    deficient = {z for z in range(N) if len(adj[z]) == 2}
    initial_deficit = len(deficient)
    require(initial_deficit == len(data["deficient"]) + m - 4,
            "Incorrect protected deficit count")
    stats = {"direct_additions": 0, "remote_switches": 0,
             "per_step_invariant_checks": 0, "new_edge_short_cycle_checks": 0,
             "minimum_available_remote_vertices": m, "maximum_excluded_vertices": 0,
             "maximum_a_ball_size": 0, "maximum_b_ball_size": 0,
             "maximum_matching_image_size": 0, "direct_additions_with_w_equal_b": 0,
             "switches_adding_core_core_edges": 0}

    def add(e):
        x, y = e
        require(e not in current and x not in partner and y not in partner,
                "An added edge violates the matching invariant")
        current.add(e)
        adj[x].add(y)
        adj[y].add(x)
        partner[x], partner[y] = y, x

    def remove(e):
        x, y = e
        require(e in current and e not in protected, "Protected edge removal")
        current.remove(e)
        adj[x].remove(y)
        adj[y].remove(x)
        del partner[x], partner[y]

    while deficient:
        require(len(deficient) >= 2 and len(deficient) % 2 == 0, "Deficit parity")
        a, b = sorted(deficient)[:2]
        da, db = ball(adj, a, g - 2), ball(adj, b, g - 2)
        image_b = {partner[z] for z in db if z in partner}
        require(len(da) <= 2 ** (g - 1) - 1 and len(db) <= 2 ** (g - 1) - 1,
                "The degree-two ball bound failed")
        require(b not in partner and len(image_b) <= len(db) - 1,
                "The matching-image improvement failed")
        excluded = set(da) | image_b | {p, q}
        require(len(excluded) <= m - 1, "The forbidden-set bound failed")
        candidates = [w for w in range(N0, N) if w not in excluded]
        require(candidates, "No eligible remote outer vertex")
        w = candidates[0]
        stats["minimum_available_remote_vertices"] = min(
            stats["minimum_available_remote_vertices"], len(candidates))
        for key, value in (("maximum_excluded_vertices", len(excluded)),
                           ("maximum_a_ball_size", len(da)),
                           ("maximum_b_ball_size", len(db)),
                           ("maximum_matching_image_size", len(image_b))):
            stats[key] = max(stats[key], value)
        old_edges, old_deficits = len(current), len(deficient)
        new_edges = [edge(a, w)]
        if len(adj[w]) == 2:
            add(new_edges[0])
            deficient.remove(a)
            deficient.remove(w)
            stats["direct_additions"] += 1
            stats["direct_additions_with_w_equal_b"] += int(w == b)
        else:
            require(protected_degrees[w] == 2 and w in partner,
                    "A remote cubic vertex lacks its unprotected edge")
            y = partner[w]
            require(len({a, b, w, y}) == 4, "Switch endpoints not distinct")
            require(y not in db, "The partner is too close to b")
            require(da.get(y, g - 1) >= g - 2 and db.get(w, g - 1) >= g - 2,
                    "A cross-distance lower bound failed")
            new_edges.append(edge(b, y))
            remove(edge(w, y))
            for e in new_edges:
                add(e)
            deficient.remove(a)
            deficient.remove(b)
            stats["remote_switches"] += 1
            stats["switches_adding_core_core_edges"] += int(b < N0 and y < N0)
        require(len(current) == old_edges + 1 and len(deficient) == old_deficits - 2,
                "An augmentation has the wrong net effect")
        require(protected <= current, "A protected edge was lost")
        require(all(len(neighbors) in (2, 3) for neighbors in adj), "Invalid degree")
        require(deficient == {z for z in range(N) if len(adj[z]) == 2},
                "Incorrect maintained deficiency set")
        independent_partner = {}
        for x, y in current - protected:
            require(x not in independent_partner and y not in independent_partner,
                    "Unprotected edges are not a matching")
            require(protected_degrees[x] == protected_degrees[y] == 2,
                    "Unprotected edge touches a protected-degree-three vertex")
            independent_partner[x], independent_partner[y] = y, x
        require(independent_partner == partner, "Incorrect matching-partner map")
        # Any newly created short cycle contains a new edge. Search in the
        # updated graph with that edge removed, including the other new edge.
        for e in new_edges:
            require(e[1] not in ball(adj, e[0], g - 2, ignored=e),
                    "An augmentation introduced a short cycle")
            stats["new_edge_short_cycle_checks"] += 1
        stats["per_step_invariant_checks"] += 1

    require(all(len(neighbors) == 3 for neighbors in adj), "Final graph not cubic")
    require(2 * len(current) == 3 * N, "Cubic edge count")
    require(stats["per_step_invariant_checks"] == initial_deficit // 2,
            "Incorrect augmentation count")
    measured = girth(adj)
    require(measured >= g, "Independent final girth check failed")
    require(connectivity_and_articulations(adj) == (1, set()),
            "Independent final 2-connectivity check failed")
    data.update({"order": N, "outer_order": m, "host": current,
                 "protected": protected, "fixed_matching": fixed,
                 "connectors": connectors, "initial_deficit": initial_deficit,
                 "protected_girth": protected_girth, "host_girth": measured,
                 "completion": stats})
    return data


def embedded_matching(data, base):
    n, length, partner = data["n"], data["length"], {}
    matching = set(data["fixed_matching"])
    for u, v in base:
        partner[u], partner[v] = v, u
        matching.add(edge(data["ports"][u, v], data["ports"][v, u]))
    for u in range(n):
        chosen = data["ports"][u, partner[u]] - u * length
        require(chosen % 2 == 0, "Incorrect port parity")
        for j in range(0, chosen, 2):
            matching.add(edge(u * length + j, u * length + j + 1))
        for j in range(chosen + 1, length - 1, 2):
            matching.add(edge(u * length + j, u * length + j + 1))
    require(matching <= data["host"], "Lifted matching uses a missing edge")
    degrees = [0] * data["order"]
    for u, v in matching:
        degrees[u] += 1
        degrees[v] += 1
    require(all(d == 1 for d in degrees), "Lifted matching is not perfect")
    keep = data["core"] | data["fixed_matching"]
    require(matching <= keep and 2 * len(matching & keep) == data["order"],
            "Lifted column is not on the exposed face")
    require(matching - data["core"] == data["fixed_matching"],
            "The outer matching is not fixed")
    return matching


def odd_rows(data):
    n, length, rows = data["n"], data["length"], []
    for subset in range(1 << n):
        if subset.bit_count() % 2 != 1:
            continue
        vertices = 0
        for u in range(n):
            if (subset >> u) & 1:
                vertices |= ((1 << length) - 1) << (u * length)
        cardinality = vertices.bit_count()
        require(cardinality == length * subset.bit_count() and cardinality % 2 == 1,
                "Incorrect lifted odd-row cardinality")
        rows.append((subset, vertices, cardinality, 2 * subset.bit_count() <= n))
    return rows


def internal_count(matching, vertices):
    return sum(bool((vertices >> u) & 1) and bool((vertices >> v) & 1)
               for u, v in matching)


def cut_count(matching, vertices):
    return sum(((vertices >> u) & 1) != ((vertices >> v) & 1)
               for u, v in matching)


def verify_instance(n, g):
    data = complete_selector(n, g)
    N, N0, rows = data["order"], data["core_order"], odd_rows(data)
    retained = [row for row in rows if row[3]]
    full = (1 << n) - 1
    canonical = {min(row[0], full ^ row[0]) for row in rows}
    canonical_retained = {min(row[0], full ^ row[0]) for row in retained}
    require(canonical == canonical_retained, "Complement compression loses a cut")
    epsilon, rho = Fraction(1, N), Fraction(1, 2)
    margin = min(rho - epsilon * (row[2] - 1) for row in retained)
    require(margin > 0 and all(2 * row[2] <= N0 for row in retained),
            "Incorrect retained-row cardinality or margin")
    counts = {"base_perfect_matchings": 0, "exposed_face_columns": 0,
              "all_odd_row_slack_identities": 0, "complement_row_equalities": 0,
              "retained_row_slack_identities": 0,
              "outer_scaled_perfect_matching_checks": 0,
              "outer_scaled_greedy_matching_checks": 0}
    for base in perfect_matchings(tuple(range(n))):
        counts["base_perfect_matchings"] += 1
        lifted = embedded_matching(data, base)
        counts["exposed_face_columns"] += 1
        # The omitted fixed outer edges have both ends outside every U_S.
        core_matching = lifted & data["core"]
        for subset, vertices, cardinality, keep_row in rows:
            inside = internal_count(core_matching, vertices)
            crossing_host, crossing_base = cut_count(core_matching, vertices), cut_count(base, subset)
            require(2 * inside + crossing_host == cardinality, "Host degree/cut identity")
            require(crossing_host == crossing_base, "Base-to-host cut identity")
            target = Fraction(crossing_base - 1) + rho
            value = Fraction(cardinality - 1) + rho - 2 * inside
            require(value == target and target >= rho, "Shifted slack identity")
            require(crossing_base == cut_count(base, full ^ subset), "Complement-row equality")
            require(cardinality - 2 * inside == crossing_base, "Rho=1 sanity identity")
            counts["all_odd_row_slack_identities"] += 1
            counts["complement_row_equalities"] += 1
            if keep_row:
                outer = Fraction(cardinality - 1) + rho - 2 * (1 + epsilon) * inside
                require(outer >= rho - epsilon * (cardinality - 1) > 0,
                        "A retained radial outer test failed")
                counts["retained_row_slack_identities"] += 1
                counts["outer_scaled_perfect_matching_checks"] += 1
    expected_pm = 1
    for k in range(1, n, 2):
        expected_pm *= k
    require(counts["base_perfect_matchings"] == expected_pm, "Incomplete PM enumeration")
    require(counts["all_odd_row_slack_identities"] == expected_pm * 2 ** (n - 1),
            "Incomplete odd-row enumeration")

    # These are additional samples of host matchings, not an enumeration
    # of all host matchings. They may use the newly introduced edges.
    rng, edges = random.Random(84000 + 100 * n + g), sorted(data["host"])
    for _ in range(20):
        rng.shuffle(edges)
        used, matching = set(), []
        for u, v in edges:
            if u not in used and v not in used:
                matching.append((u, v))
                used.update((u, v))
        for _, vertices, cardinality, _ in retained:
            inside = internal_count(matching, vertices)
            require(2 * inside <= cardinality - 1, "Odd-set matching bound")
            value = Fraction(cardinality - 1) + rho - 2 * (1 + epsilon) * inside
            require(value >= rho - epsilon * (cardinality - 1) > 0,
                    "A sampled host radial test failed")
            counts["outer_scaled_greedy_matching_checks"] += 1
    return {"n": n, "girth_target": g, "t": data["t"],
            "selector_path_order": data["length"], "core_order": N0,
            "outer_cycle_order": data["outer_order"], "host_order": N,
            "host_edges": len(data["host"]), "degree_two_core_vertices": len(data["deficient"]),
            "initial_protected_deficit": data["initial_deficit"],
            "core_girth": data["core_girth"], "protected_girth": data["protected_girth"],
            "host_girth": data["host_girth"], "core_two_vertex_connected": True,
            "protected_two_vertex_connected": True, "host_two_vertex_connected": True,
            "host_cubic": True, "protected_graph_preserved_at_every_step": True,
            "unprotected_matching_verified_at_every_step": True,
            "girth_verified_at_every_augmentation": True, "completion": data["completion"],
            "all_odd_rows": len(rows), "retained_odd_rows": len(retained),
            "distinct_complement_cut_pairs": len(canonical),
            "max_retained_host_row_order": max(row[2] for row in retained),
            "epsilon": str(epsilon), "rho": str(rho),
            "minimum_proved_retained_row_margin": str(margin),
            "sampled_greedy_host_matchings": 20, **counts, "status": "PASS"}


def verify_parameter_case(n, a):
    """Replace positive rational-exponent comparisons by integer powers."""
    b = min(a, Fraction(1))
    bp, bq = b.numerator, b.denominator
    g = 4
    while True:
        t, length, N0 = selector_parameters(n, g)
        if 2 ** (bp * g) >= N0 ** bq:
            break
        g += 1
    N = N0 + 2 ** g
    require(g > 4, "The checked n>=4 domain should not select the boundary g=4")
    previous_N0 = selector_parameters(n, g - 1)[2]
    require(2 ** (bp * (g - 1)) < previous_N0 ** bq, "Selected g is not minimal")
    require(N0 ** bq <= 2 ** (bp * g) < 2 ** bp * N0 ** bq,
            "Minimality comparison failed")
    require(N0 <= 2 ** g and 2 ** g < N <= 2 ** (g + 1),
            "The size window and g>=log2(N)-1 comparison failed")
    # For epsilon=N^{-a}, |U|<=N0/2 and rho=1/2, N^a>=N0
    # implies epsilon*(|U|-1)<rho, with no floating-point evaluation.
    require(N ** a.numerator >= N0 ** a.denominator,
            "The quantified approximation condition N^a>=N0 failed")
    max_odd_row = n // 2
    if max_odd_row % 2 == 0:
        max_odd_row -= 1
    max_cardinality = length * max_odd_row
    require(N ** a.numerator > (2 * (max_cardinality - 1)) ** a.denominator,
            "The strict retained-row margin condition failed")
    require(12 * N0 >= n * n * g and 2 * N0 <= n * n * g,
            "The uniform selector-order comparison failed")
    require(N0 ** bq <= N ** bp < 4 ** bp * N0 ** bq,
            "The N^b-to-N0 comparison failed")
    return {"n": n, "a": str(a), "b": str(b), "g": g, "t": t,
            "selector_path_order": length, "core_order": N0,
            "outer_cycle_order": 2 ** g, "host_order": N,
            "max_retained_host_row_order": max_cardinality,
            "selection_minimal": True,
            "selection_check": "2^(numerator(b)*g) >= N0^denominator(b)",
            "approximation_check": "N^numerator(a) >= N0^denominator(a)",
            "strict_row_check": "N^numerator(a) > [2*(max_cardinality-1)]^denominator(a)",
            "logarithmic_girth_check": "2^g < N <= 2^(g+1)",
            "selector_size_check": "n^2*g/12 <= N0 <= n^2*g/2",
            "rate_scale_check": "N0 <= N^b < 4^b*N0",
            "constructed_graph": False, "status": "PASS"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=Path(__file__).with_name("finite-verification.json"))
    args = parser.parse_args()
    pairs = [(n, g) for n in (4, 6, 8) for g in (4, 5, 6, 8, 9)]
    pairs.append((4, 10))  # Exercise t=2 under the optimized selector formula.
    instances = []
    for n, g in pairs:
        result = verify_instance(n, g)
        instances.append(result)
        print(json.dumps({"n": n, "g": g, "N": result["host_order"],
                          "host_girth": result["host_girth"],
                          "direct_additions": result["completion"]["direct_additions"],
                          "remote_switches": result["completion"]["remote_switches"],
                          "status": result["status"]}), flush=True)
    parameter_ns = list(range(4, 66, 2)) + [128, 256, 512, 1024, 10_000,
                                          1_000_000, 2 ** 32, 10 ** 12]
    parameter_cases = [verify_parameter_case(n, a)
                       for a in (Fraction(1, 2), Fraction(1), Fraction(2))
                       for n in parameter_ns]
    summable = ["base_perfect_matchings", "all_odd_row_slack_identities",
                "retained_row_slack_identities", "complement_row_equalities",
                "outer_scaled_perfect_matching_checks", "outer_scaled_greedy_matching_checks",
                "exposed_face_columns"]
    totals = {key: sum(item[key] for item in instances) for key in summable}
    for key in ("direct_additions", "remote_switches", "per_step_invariant_checks",
                "new_edge_short_cycle_checks", "direct_additions_with_w_equal_b",
                "switches_adding_core_core_edges"):
        totals[key] = sum(item["completion"][key] for item in instances)
    require(totals["direct_additions"] > 0 and totals["remote_switches"] > 0,
            "Both augmentation types must be exercised")
    totals.update({"constructed_instances": len(instances),
                   "parameter_only_cases": len(parameter_cases)})
    report = {
        "date": "2027-01-01", "round": "R04",
        "arithmetic": "exact Python integers and fractions.Fraction; no floating point",
        "completion_formula": "N=N0+2^g",
        "selector_formula": "t=max(1,ceil((g-3)/6)); N0=n*(2*t*(n-2)+1)",
        "remote_rule": "w outside B(a,g-2) union M(B(b,g-2)) union {p,q}",
        "matching_image_definition": "M(B)={partner(z): z in B and z covered by unprotected M}",
        "deterministic_policy": "smallest two deficient labels; smallest eligible outer label",
        "scope": "finite graph constructions, exact slack identities, and exact parameter inequalities",
        "all_base_perfect_matchings_enumerated": True,
        "all_odd_cut_rows_checked_for_slack_identity": True,
        "outer_validity_rows": "odd S with |S|<=n/2, covering every complement cut pair",
        "all_host_matchings_enumerated": False,
        "external_shifted_psd_rank_theorem_checked_by_this_program": False,
        "asymptotic_lower_bound_proved_by_this_program": False,
        "lean_certificate": False,
        "instances": instances, "parameter_sweep": parameter_cases,
        "totals": totals, "status": "PASS",
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "totals": totals,
                      "report": str(args.output.resolve())}, indent=2))


if __name__ == "__main__":
    main()
