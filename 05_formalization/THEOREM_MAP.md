# Preprint 1.0 — Formal theorem map


This document preserves the detailed R05 map of the R04 mathematical claims
and adds the two wrappers compiled for the current manuscript. The original
mathematical baseline is private commit
`1eaae766c3b65ecb25f0c4234ce89461a3b3e8e6`. The current manuscript inventory
is `../02_validation/MANUSCRIPT-COVERAGE.md`. Module paths below are relative
to `formal/PSDHighGirth/`; current execution evidence is identified in §13.

## 0. Manuscript-facing wrappers in Preprint 1.0

| Manuscript endpoint | Compiled declaration | Module |
|---|---|---|
| Central barrier at the literal relative error `1/N`, with exponent `sqrt(N/log N)` and a positive constant chosen before the graph-size threshold and body | `PSDHighGirth.Manuscript.central_barrier_inverse_order` | `ManuscriptCentral.lean` |
| Exponential order lower bound for arbitrary real PSD factors of the explicitly expanded odd-cut/perfect-matching matrix at shift `1/2` | `PSDHighGirth.ManuscriptSourceAudit.actual_factor_order_exponential` | `ManuscriptSource.lean` |

Both modules are imported by `formal/PSDHighGirth.lean`. The second wrapper
states the factor-order conclusion directly: its hypotheses specify positive
semidefinite factors and their trace-product entries, without a PSD-rank
predicate or a source-rank assumption. These wrappers are included in the
current aggregate compilation and global axiom audit.

The mathematical map in §§1–14 retains its original Spanish exposition.
Names are fully qualified except where a namespace is stated explicitly.
The written-to-formal correspondence remains a separate review obligation;
a successful build by itself does not establish it.

## Preprint 1.0 extensions

| Result | Endpoint |
|---|---|
| Exact perfect-matching polytope | `PSDHighGirth.ExactPerfectMatching.exact_perfect_matching_exponential` |
| Fixed girth, inverse-order accuracy | `PSDHighGirth.FixedGirth.fixed_girth_inverse_order` |
| Faster common family | `PSDHighGirth.FastCommonFamily.universal_family` |
| Divergence of host order | `PSDHighGirth.FastCommonFamily.family_order_tends_to_infinity` |
| Faster family, every polynomial | `PSDHighGirth.FastCommonFamily.every_polynomial` |
| Faster family, powered intrinsic coordinates | `PSDHighGirth.FastCommonConsequences.fast_common_intrinsic` |
| Fixed girth, powered intrinsic coordinates | `PSDHighGirth.FastCommonConsequences.fixed_girth_intrinsic` |

These seven new modules are included in the aggregate and the transitive
axiom audit. See the [execution receipt](../04_integrity/independent-replay/REBUILD_RECEIPT.json).

## 1. Convenciones y alcance

`PSDHighGirth.HasAffinePSDLift K q` significa que `K` es la imagen afín exacta de una sección afín del cono PSD real de orden `q`. Los extremos principales cuantifican sobre todo `K`, todo orden natural `q` y todo lift admisible. No suponen que `K` sea poliédrico, cerrado, simétrico ni estrictamente factible. La existencia del lift implica la convexidad pertinente.

Las cotas de complejidad se expresan para cada orden `q` de un lift. No se define por separado un mínimo con valor infinito. Si no existe lift finito, la formulación universal permanece válida.

Los grafos son `SimpleGraph` sobre tipos finitos. `Graph.GirthAtLeast` se define mediante longitudes de ciclos; los grados y la conectividad después de borrar cada vértice son propiedades del grafo construido. Los politopos son envolventes convexas de incidencias de matchings reales.

**S general frente al resultado necesario.** R04 cita S para cada desplazamiento fijo `0<ρ<1`. R05 prueba **`ρ=1/2`**, exactamente el caso utilizado por A y B. No se certifica aquí S para todos los desplazamientos ni una constante uniforme en ellos. La transferencia y la tolerancia pueden admitir un `ρ` general sin que eso proporcione dureza del rango para todo `ρ`.

En los extremos auditados, `#print axioms` solo devuelve los axiomas estándar `propext`, `Classical.choice` y `Quot.sound`. Positividad de `a`, inclusiones de `K` y existencia de un lift son hipótesis declaradas; no son entradas externas de rango, expansión ni positividad de una pseudoexpectación.

## 2. Fuente positiva: S para ρ=1/2

| Contenido | Extremo Lean compilado | Módulo |
|---|---|---|
| Matriz real de cortes impares contra matchings perfectos, entrada `crossingCount−1+ρ` | `PSDHighGirth.ShiftedMatching.shiftedSlack` | `ShiftedMatchingModel.lean` |
| No negatividad y rango alcanzado | `PSDHighGirth.ShiftedMatching.shiftedSlack_nonneg`; `PSDHighGirth.ShiftedMatching.shiftedPsdRank_attained` | `ShiftedMatchingModel.lean` |
| Exclusión de factorizaciones pequeñas | `PSDHighGirth.ShiftedRankSource.no_small_factors` | `ShiftedRankSource.lean` |
| Cota entera estricta que elimina el `+1` del lift | `PSDHighGirth.ShiftedRankSource.shifted_rank_gt_power` | `ShiftedRankSource.lean` |
| Cota exponencial con constante construida | `PSDHighGirth.ShiftedRankSource.exponential_shifted_rank` | `ShiftedRankSource.lean` |
| Enunciado fuente autosuficiente | **`PSDHighGirth.ShiftedRankSource.fixed_half_exponential`** | `ShiftedRankSource.lean` |

El último extremo afirma `∃β>0, ∃n₀, ∀n≥n₀` par, `2^(β n) ≤ rankPSD A_n(1/2)`. No recibe S, una cota de rango, un expansor, un canal local ni positividad del funcional como hipótesis.

| Bloque de la prueba fuente | Declaración compilada |
|---|---|
| Descomposición PSD ortogonal | `PSDHighGirth.PSDSplitting.exists_splitting_fintype` |
| Canal local concreto con varianza controlada | `PSDHighGirth.LocalChannels.concreteChannel` |
| Existencia de expansión mediante permutaciones | `PSDHighGirth.Expanders.exists_expanding_permutations` |
| Funcional de paridad: cuadrados de grado bajo, valor negativo y cota absoluta | `PSDHighGirth.ParitySystem.functional_square`; `PSDHighGirth.ParitySystem.functional_shift`; `PSDHighGirth.ParitySystem.functional_bound` |
| Normalización efectiva de factores | `PSDHighGirth.ShiftedMatching.shifted_factors_normalized` |
| Aproximación cuantificada por cuadrados de grado bajo | `PSDHighGirth.ProductSquareSmoothing.exists_sequence_pairing_approximation` |
| Identidad exacta con discrepancias | `PSDHighGirth.ConcreteMatchingBridge.pairing_exact` |
| Contradicción por el funcional | `PSDHighGirth.ApproximationObstruction.parity_obstruction` |

El material previamente seleccionado de OpenAI Math, fijado en `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, terminaba en un resultado **no desplazado y superpolinomial**. No se presenta aquel extremo como prueba de S. La nueva cadena se distingue en `source-rank/SOURCE_RANK_AUDIT.md` y `source-rank/SOURCE_KERNEL_AUDIT.txt`. La cota superior para `ρ=1`, `PSDHighGirth.ShiftedMatching.endpoint_one_rank_le_square`, tampoco se interpreta como dureza en ese extremo.

## 3. Teorema A: familia dependiente de la precisión

**`PSDHighGirth.main_theorem_A`**, en `MainTheoremA.lean`, produce para cada `a>0` y cada orden mínimo `M` un grafo simple cúbico `H` de orden `N≥M`, un entero `g≥4`, girth al menos `g`, conectividad después de borrar cualquier vértice y `log₂N−1≤g`. Todo lift de orden `q` de un `K` con

\[
P_M(H)\subseteq K\subseteq(1+N^{-a})P_M(H)
\]

satisface

\[
2^{c_A N^{\min(a,1)/2}/\sqrt{\log N}}\le q,
\qquad c_A=\texttt{sourceExponent}\sqrt{\log(2)/2}>0.
\]

`PSDHighGirth.robustExponentConstant_pos` prueba la positividad de esa constante. La cota es uniforme sobre los cuerpos admisibles.

La formulación para **cada parámetro fuente par suficientemente grande** es `PSDHighGirth.balanced_family_on_source`, en `BalancedFamily.lean`. Para `0<b≤1` y cada `n` par sobre el umbral fuente, construye un mismo host válido para **todos** los `a≥b`. Con `b=min(a,1)` da la familia de R04; con `b=1`, una misma familia sirve para todos los `a≥1`.

`PSDHighGirth.exists_cubic_host_exponential_transfer` da el puente intermedio para errores generales no negativos con presupuesto `εN₀≤1`. Usa la fuente demostrada, sin una hipótesis S.

## 4. Teorema B: familia elegida antes de la precisión

El extremo es **`PSDHighGirth.MainTheoremB.universal_family`**, en `MainTheoremB.lean`. `PSDHighGirth.MainTheoremB.commonHost k` se define antes de introducir `a`. La reindexación `n_k=2^(k+4)`, `g_k=(k+4)^2` hace válidos los requisitos finitos desde `k=0`.

| Afirmación | Extremo Lean compilado |
|---|---|
| Cubicidad, girth y conectividad después de borrar vértices | `PSDHighGirth.MainTheoremB.commonHost_spec` |
| `2^g≤N≤2^(g+1)` y `log₂N−1≤g` | `PSDHighGirth.MainTheoremB.family_order_bounds`; `PSDHighGirth.MainTheoremB.family_girth_log` |
| Órdenes no acotados | `PSDHighGirth.MainTheoremB.family_unbounded` |
| Cota eventual para cada precisión fija | `PSDHighGirth.MainTheoremB.every_precision` |
| Orden de cuantificadores completo | `PSDHighGirth.MainTheoremB.universal_family` |
| La tasa domina cada potencia fija del orden | `PSDHighGirth.MainTheoremB.displayed_rate_superpolynomial` |
| Para cada `a>0,d≥0`, eventualmente todo lift admisible tiene `q≥N^d` | `PSDHighGirth.MainTheoremB.every_polynomial_lower_bound` |

La cota explícita es `2^(c_B 2^sqrt(log₂N_k))≤q`, donde `c_B=sourceExponent/2>0`. La familia y la constante son independientes de `a`; el umbral puede depender de `a`. Los dos últimos extremos, en `SuperpolynomialFamily.lean`, expresan la consecuencia superpolinomial por cuantificadores eventuales. No se les atribuye un `Tendsto` de un cociente ausente de sus firmas.

## 5. Completación cúbica aditiva: R04, §2

El extremo conjunto para **un núcleo finito arbitrario** es **`PSDHighGirth.GeneralCompletion.exists_general_completion`**, en `GeneralCompletionTheorem.lean`. Sus hipótesis son las del lema: orden par, grados dos o tres, girth al menos `g≥4`, conectividad y conectividad después de borrar cada vértice, dos vértices distintos de grado dos y un pairing perfecto soportado en `G`.

Produce `H` sobre `Fin(card V+2^g)`, cúbico, conectado y conectado tras cada borrado, con girth al menos `g` y una inclusión explícita de las aristas de `G`. También produce un mismo matching exterior `P₀`, presente en `H`, que extiende **todos** los pairings perfectos de `G`. Da dos mapas afines inversos entre el politopo real de pairings de `G` y una cara expuesta tanto de `P_M(H)` como de `P_PM(H)`. La cara es no vacía y propia dentro de `P_M(H)`, con el origen como testigo exterior. No se afirma que sea propia dentro de `P_PM(H)`.

La fuente `graphPairingPolytope G` se expresa en coordenadas de pares ordenados; no es un politopo abstracto supuesto. `PSDHighGirth.GeneralCoreCoordinates.extension_graphPairingPolytope_eq` identifica su imagen con `corePerfectPolytope` de las aristas reales, y `PSDHighGirth.GeneralCoreCoordinates.exists_pairing_of_corePerfect` recupera el pairing desde incidencias únicas. Los datos de cara y los mapas se construyen, no se piden como entrada.

| Obligación de la construcción | Declaración compilada | Módulo |
|---|---|---|
| Completación gráfica general y orden exacto | `PSDHighGirth.Graph.exists_additive_cubic_completion`; `PSDHighGirth.Graph.additive_completion_order` | `Graph/AdditiveCompletion.lean` |
| Bolas reales y cota con centro de grado dos | `PSDHighGirth.Graph.mem_seen_iff_walk`; `PSDHighGirth.Graph.bfs_seen_card_add_one_le` | `Graph/FiniteBFS.lean` |
| Inyección de compañeros y ahorro de una unidad | `PSDHighGirth.Graph.PartialMatching.imageFinset_card_add_one_le` | `Graph/MatchingImage.lean` |
| Vértice remoto exterior | `PSDHighGirth.Graph.exists_remote_vertex` | `Graph/RemoteVertex.lean` |
| Preservación de girth por adición y cambio de aristas | `PSDHighGirth.Graph.girthAtLeast_add_edge`; `PSDHighGirth.Graph.girthAtLeast_switch_edges` | `Graph/EdgeGirth.lean` |
| Preservación de conectividad después de borrar vértices | `PSDHighGirth.Graph.PartialMatching.preserves_vertex_deleted_connectivity` | `Graph/ProtectedInvariant.lean` |
| Secuencia de aumentos con invariantes y cardinal cubierto `2i` | `PSDHighGirth.Graph.PartialMatching.completion_trace`; `PSDHighGirth.Graph.PartialMatching.reservoir_completion_trace` | `Graph/CompletionSteps.lean` |
| Deficiencia inicial exacta y terminación tras `(d+2^g−4)/2` pasos | `PSDHighGirth.Graph.exterior_protected_deficit`; `PSDHighGirth.Graph.exterior_completion_trace` | `Graph/CompletionSteps.lean` |
| Especialización a selectores | `PSDHighGirth.Graph.selector_completion_trace`; `PSDHighGirth.Graph.core_completion_steps` | `Graph/SelectorCompletionTrace.lean` |

La completación gráfica no exige un matching perfecto para construir `H`; ese dato interviene al construir la cara. Se permiten aristas nuevas entre vértices del núcleo: `G` no se afirma inducido.

## 6. Selectores y conteos: R04, §3

En el namespace `PSDHighGirth.Selectors`, `core_order` da `n(2t(n−2)+1)`, `core_degree_two_or_three` los grados efectivos, y `degree_three_vertices_count` y `degree_two_vertices_count` sus cardinales. `core_connected`, `core_connected_after_delete` y `core_girth` prueban conectividad y girth al menos `6t+3` del selector real.

`PSDHighGirth.Selectors.corePairing` extiende un pairing base y `PSDHighGirth.Selectors.corePairing_adjacent` prueba su soporte. El inverso es `PSDHighGirth.Selectors.exists_basePairing_of_core`; `PSDHighGirth.Selectors.corePairing_projectCorePairing` devuelve el pairing original al proyectarlo y extenderlo. Se clasifican **todos** los matchings perfectos del núcleo, no solo una subfamilia.

| Afirmación | Extremo Lean compilado |
|---|---|
| Separación `t(g)=(g+2)/6` en naturales; `t(g)≤t ↔ g≤6t+3` | `PSDHighGirth.Parameters.selectorSpacing`; `PSDHighGirth.Parameters.selectorSpacing_le_iff` |
| Orden mínimo entre selectores uniformemente espaciados admisibles | `PSDHighGirth.Parameters.minimum_selector_order` |
| Deficiencia par y al menos dos | `PSDHighGirth.Parameters.deficit_even`; `PSDHighGirth.Parameters.deficit_at_least_two` |
| Identidad exacta para separación uniforme | `PSDHighGirth.Parameters.uniform_selector_deficit_identity` |
| `2d−N₀=n[2(t−1)(n−2)+3]` y positividad | `PSDHighGirth.Parameters.deficit_density_identity`; `PSDHighGirth.Parameters.deficit_majority` |
| `g/9≤t(g)≤g/4` | `PSDHighGirth.Parameters.spacing_lower`; `PSDHighGirth.Parameters.spacing_upper` |
| `n²g/9≤N₀≤n²g/2` | `PSDHighGirth.Parameters.core_lower`; `PSDHighGirth.Parameters.core_upper` |

Para `g≥4`, la fórmula natural de `selectorSpacing` coincide con `max(1,ceil((g−3)/6))`. El extremo de minimalidad expresa la condición combinatoria exacta sin depender de una convención de redondeo real.

## 7. Caras y coordenadas efectivas del politopo de K_n

El extremo concreto es **`PSDHighGirth.CompleteGraphHostFace.exists_cubic_host_both_faces`**, en `CompleteGraphPerfectFace.lean`. Para `n≥4` par y `g≥4`, produce el host cúbico de orden exacto, las propiedades de girth y conectividad, y mapas afines entre el politopo usual de matchings perfectos de `K_n`, en coordenadas `Edge n`, y una misma cara de ambos politopos del host.

| Puente formal | Declaración compilada | Módulo |
|---|---|---|
| Pairings y politopo usual de matchings perfectos de `K_n` | `PSDHighGirth.CompleteMatchingCoordinates.complete_matching_coordinate_isomorphism` | `CompleteMatchingCoordinates.lean` |
| Isomorfismo entre el politopo base y el núcleo selector | `PSDHighGirth.Selectors.CoreAffineIso.core_affine_isomorphism` | `Selectors/CoreAffineIso.lean` |
| Extensión y restricción de coordenadas | `PSDHighGirth.PairingCoordinates.restriction_extension_on_polytope` | `PairingCoordinateEmbedding.lean` |
| Todo matching perfecto del núcleo ambiente corresponde a un pairing real | `PSDHighGirth.HostCorePairing.exists_pairing_of_corePerfect` | `HostCorePairing.lean` |
| Igualdad de la imagen de coordenadas del núcleo | `PSDHighGirth.CompleteGraphHostFace.extension_image_core` | `CompleteGraphHostFace.lean` |
| Imagen afín, ambos inversos, funcional soporte, no vacuidad y propiedad en `P_M(H)` | `PSDHighGirth.CompleteGraphHostFace.complete_graph_host_face_isomorphism` | `CompleteGraphHostFace.lean` |
| La misma cara dentro de `P_PM(H)` | `PSDHighGirth.CompleteGraphHostFace.complete_graph_perfect_host_face_isomorphism` | `CompleteGraphPerfectFace.lean` |
| Host y ambas caras con todos los datos auxiliares construidos | `PSDHighGirth.CompleteGraphHostFace.exists_cubic_host_both_faces` | `CompleteGraphPerfectFace.lean` |

`PSDHighGirth.MatchingPolytope.kept_perfect_face_eq`, en `PerfectMatchingFace.lean`, identifica las dos intersecciones con el hiperplano `keptWeight=N/2`. `PSDHighGirth.MatchingPolytope.graphPerfectPolytope_cardinality_face` identifica además el politopo perfecto como cara de cardinalidad del politopo de todos los matchings. La palabra **propia** se certifica para la cara de `P_M(H)`; no se añade esa afirmación para su realización dentro de `P_PM(H)`.

## 8. Complementación, factorización y tolerancia exacta: R04, §4

| Afirmación | Extremo Lean compilado | Módulo |
|---|---|---|
| Una fila y su complemento coinciden | `PSDHighGirth.ShiftedMatching.shiftedSlack_complement` | `ShiftedMatchingModel.lean` |
| Equivalencia de factorizaciones y mismo rango al retener solo filas pequeñas | `PSDHighGirth.ShiftedMatching.factors_iff_smallRows`; `PSDHighGirth.ShiftedMatching.rank_eq_smallRows` | `ShiftedMatchingModel.lean` |
| Cardinal de la unión de selectores y presupuesto de fila | `PSDHighGirth.HostEmbedding.hostCut_card`; `PSDHighGirth.HostEmbedding.hostCut_budget` | `HostEmbedding.lean` |
| Identidad de cruces de los matchings embebidos | `PSDHighGirth.HostEmbedding.host_crossingCount` | `HostEmbedding.lean` |
| Factorización de evaluaciones finitas a orden `q+1`, sin Slater | `PSDHighGirth.affine_lift_finite_test_factorization` | `AffineLiftTransfer.lean` |
| Transferencia al rango desplazado | `PSDHighGirth.RobustTransfer.shifted_rank_le_lift_add_one` | `RobustTransfer.lean` |
| Presupuesto suficiente de mitad de desplazamiento | `PSDHighGirth.RobustTransfer.half_shift_budget` | `RobustTransfer.lean` |

La factorización usa realmente la coordenada adicional de `diag(X,1)`. Los casos de suma positiva y cero, incluida la dirección de recesión, se prueban mediante `PSDHighGirth.AffineTests.affine_evaluation_nonneg_of_pos`, `PSDHighGirth.AffineTests.affine_evaluation_nonneg_of_zero` y `PSDHighGirth.AffineTests.affine_test_certificate` en `AffineTestFactorization.lean`. No se introduce factibilidad estricta ni un dual óptimo como entrada.

`ExactTolerance.lean`, namespace `PSDHighGirth.ExactTolerance`, define

\[
s_*=n/2-\mathbf1_{4\mid n},\qquad D=L s_*-1.
\]

| Alcance | Extremo Lean compilado |
|---|---|
| Fórmula y maximalidad de `s_*` | `PSDHighGirth.ExactTolerance.maxOddRow_properties`; `PSDHighGirth.ExactTolerance.maxOddRow_maximum` |
| Matching testigo que cruza la fila maximal exactamente una vez | `PSDHighGirth.ExactTolerance.maximalSmallRow_crossing` |
| Coeficiente máximo exacto y evaluación escalada exacta | `PSDHighGirth.ExactTolerance.maximal_host_row_coefficient`; `PSDHighGirth.ExactTolerance.shiftedTest_scaled_tight` |
| Necesidad y suficiencia de `εD≤ρ` para estos tests sobre todo el cuerpo exterior | **`PSDHighGirth.ExactTolerance.test_validity_iff`** |
| Transferencia de rango con el presupuesto exacto | **`PSDHighGirth.ExactTolerance.rank_transfer_exact`** |

Con `ε≥0`, la condición se expresa como `εD≤ρ`; cuando `D>0` es la desigualdad equivalente `ε≤ρ/D`. Para `ρ=1/2`, el presupuesto suficiente `εN₀≤1` y `D≤N₀/2−1` incluyen `ε=1/N₀`. `PSDHighGirth.Parameters.complementary_row_endpoint` prueba la versión estricta `D/Z<1/2` bajo `N₀≤Z` y las cotas indicadas. La necesidad concierne a esta familia concreta de tests, no a cualquier posible transferencia de slack.

## 9. Balance crítico y optimalidad restringida: R04, §§5 y 7

| Afirmación | Extremo Lean compilado | Módulo |
|---|---|---|
| Existencia del primer balance y ventana `N₀≤2^(bg)<2N₀` | `PSDHighGirth.Parameters.exists_balancing_girth` | `AsymptoticParameters.lean` |
| Orden aditivo, `N₀≤2^g` y comparación con el reservorio | `PSDHighGirth.Parameters.balancing_order_bounds` | `AsymptoticParameters.lean` |
| Escala logarítmica del girth | `PSDHighGirth.Parameters.completedOrder_log_bounds` | `AsymptoticParameters.lean` |
| Presupuesto de aproximación para `a≥b` | `PSDHighGirth.Parameters.approximation_budget` | `AsymptoticParameters.lean` |
| `sqrt(log 2/2) N^(b/2)/sqrt(log N)≤n` | `PSDHighGirth.Parameters.source_exponent_bound` | `AsymptoticParameters.lean` |
| Resto acotado en `g−(2/b)log₂n−(1/b)log₂log₂n` | **`PSDHighGirth.Parameters.exists_critical_scale_bound`** | `CriticalScale.lean` |
| Dos constantes positivas para `N` frente a `n^(2/b)(log n)^(1/b)` | **`PSDHighGirth.Parameters.exists_critical_order_bounds`** | `CriticalOrder.lean` |

Los dos últimos extremos formalizan los `O_a(1)` y `Θ_a` de (5.10) mediante desigualdades con constantes positivas y cuantificadores explícitos para `0<b≤1`. Se preserva el factor logarítmico.

`ParameterOptimality.lean` prueba:

| Alcance restringido | Declaración compilada |
|---|---|
| El coeficiente exacto controla el tamaño del núcleo | `PSDHighGirth.ExactTolerance.core_le_five_exact_coefficient` |
| El presupuesto exacto fuerza `N₀≤(5/2)N^min(a,1)` | `PSDHighGirth.ExactTolerance.exact_budget_core_bound` |
| Techo del parámetro fuente `n` a escala logarítmica | `PSDHighGirth.ExactTolerance.exact_budget_source_upper` |
| Derivación de ambas cotas desde la validez real de los tests sobre el cuerpo exterior | **`PSDHighGirth.ExactTolerance.valid_tests_parameter_bounds`** |

El techo explícito es `n≤sqrt(45 log 2) N^(min(a,1)/2)/sqrt(log N)` bajo las hipótesis de escala y presupuesto de la firma. Junto con el balance, justifica el orden de (5.9) y la optimalidad **de esta selección de parámetros y de estos tests** en (7.1). No es una cota superior sobre la verdadera complejidad PSD del host ni excluye otros tests, fuentes de rango o selectores.

## 10. Límites efectivos de la familia universal: R04, §6

Con `C_k=coreOrder (2^k) (k^2)` y `V_k=C_k+2^(k^2)`, `UniversalParameters.lean` prueba `C_k≤2^(3k)` para `k≥4`, la dominación por el reservorio, los presupuestos eventuales y la comparación entre el exponente fuente y `2^sqrt(log₂V_k)`. Las cotas generales `core_lower` y `core_upper`, aplicadas a estos parámetros, dan las dos constantes de `C_k=Θ(4^k k²)`.

En `UniversalLimits.lean`, namespace `PSDHighGirth.Parameters`, están los límites siguientes como teoremas **`Filter.Tendsto` reales**, no solo comentarios asintóticos:

| Límite o identidad | Declaración compilada |
|---|---|
| `C_k/2^(k²)→0` | **`PSDHighGirth.Parameters.familyB_core_reservoir_tendsto_zero`** |
| `log₂V_k−k² = log(1+C_k/2^(k²))/log 2` | `PSDHighGirth.Parameters.familyB_log_remainder_identity` |
| `log₂V_k−k²→0` | **`PSDHighGirth.Parameters.familyB_log_remainder_tendsto_zero`** |
| Para cada `a>0`, `V_k^(−a) C_k→0` | **`PSDHighGirth.Parameters.familyB_precision_tendsto_zero`** |

`PSDHighGirth.Parameters.familyB_core_reservoir_geometric` y `PSDHighGirth.Parameters.familyB_precision_geometric` dan cotas por `(1/2)^k` con umbrales explícitos suficientes. La reindexación `k↦k+4` del host de B no altera estos límites. La consecuencia superpolinomial que necesita el paper está integrada en los extremos de §4.

## 11. Serie PSD y coordenadas intrínsecas: R04, §7.1

`PSDHighGirth.PaperII.matrixPowerVectors G r` es un conjunto efectivo de vectores: existe una matriz real hermítica `A`, soportada en `G`, con `1+A` PSD y coordenadas `x_e=|A_uv|^r`. La condición de soporte de un grafo simple incluye la diagonal nula. No se reemplaza este conjunto por el politopo de matchings por definición.

| Afirmación | Extremo Lean compilado | Módulo |
|---|---|---|
| Coincidencia con la formulación matricial explícita | `PSDHighGirth.PaperII.powerVectors_eq_matrixPowerVectors` | `PaperII.lean` |
| `conv Q_r(H)=P_M(H)` para `r≥2` en los hosts sin triángulos | `PSDHighGirth.PaperII.power_convexHull_eq`; `PSDHighGirth.PaperII.matrix_power_convexHull_eq` | `PaperII.lean` |
| Transporte de un lift y de las inclusiones desde las aristas intrínsecas, sin aumentar `q` | `PSDHighGirth.PaperII.intrinsic_matching_approximation`; `PSDHighGirth.PaperII.intrinsic_powered_approximation` | `PaperIIIntrinsic.lean` |
| Transferencia de cotas de complejidad a esas coordenadas | `PSDHighGirth.PaperII.intrinsic_lower_bound_transfer` | `PaperIIIntrinsic.lean` |
| A/B para los conjuntos PSD potenciados | `PSDHighGirth.main_theorem_A_powered`; `PSDHighGirth.main_theorem_B_powered` | `PaperTheorems.lean` |
| A/B en el espacio original `H.edgeSet → ℝ` | **`PSDHighGirth.main_theorem_A_intrinsic`**; **`PSDHighGirth.main_theorem_B_intrinsic`** | `PaperTheorems.lean` |

La fuente reutilizada de Paper II está fijada al commit `77e713e7bc10c748ca9b82ef9815560de33c54c6` del repositorio `jtraverso/edmonds-matching-polytope`, rama `research/psd-edmonds-paper-ii`. La procedencia y la adaptación de imports se registran en `source-paperii/SOURCE_MANIFEST.json` y `source-paperii/compat-imports.patch`. Son pruebas Lean compiladas; la identidad no entra como axioma.

## 12. Relajación LP y conteo exacto

`PSDHighGirth.DegreeRelaxation.degreePolytope G` está definido por no negatividad de cada coordenada de arista y suma incidente a cada vértice a lo sumo uno. Para girth al menos `g≥2` se demuestra

\[
P_M(G)\subseteq D(G)\subseteq
\left(1+\frac1{g-1}\right)P_M(G),
\qquad \frac1{g-1}\le\frac2g.
\]

| Afirmación | Extremo Lean compilado | Módulo |
|---|---|---|
| Las dos inclusiones | `PSDHighGirth.DegreeRelaxation.degree_sandwich` | `DegreeRelaxation.lean` |
| Cota del error por `2/g` | `PSDHighGirth.DegreeRelaxation.relative_error_le_two_div` | `DegreeRelaxation.lean` |
| Lista efectiva de desigualdades y cardinal `|E|+|V|` | `PSDHighGirth.DegreeRelaxation.degreePolytope_eq_constraints`; `PSDHighGirth.DegreeRelaxation.degree_constraint_count` | `DegreeRelaxation.lean` |
| En un grafo cúbico: `2|E|=3|V|` y `2(|E|+|V|)=5|V|` | `PSDHighGirth.Graph.cubic_edge_count`; `PSDHighGirth.Graph.cubic_degree_constraint_count` | `Graph/CubicCounts.lean` |
| Transporte a las coordenadas ambientales | `PSDHighGirth.PaperII.ordered_degree_sandwich`; `PSDHighGirth.PaperII.orderedDegree_eq_affineConstraints` | `PaperIICorollaries.lean` |
| Identidad PSD, relajación y conteo cúbico juntos | `PSDHighGirth.PaperII.cubic_power_and_degree_relaxation` | `PaperIICorollaries.lean` |
| Relajación en exactamente la misma familia común de B | **`PSDHighGirth.common_family_degree_relaxation`** | `PaperTheorems.lean` |

Se obtiene una descripción de `5N/2` desigualdades intrínsecas. Con `g≥log₂N−1`, el error es del orden `1/log N`. Esto convive con la dureza a error inversamente polinomial; no resuelve la transición entre ambos regímenes.

## 13. Evidencia de compilación y registros históricos

Los extremos se compilaron con Lean `4.35.0-rc3` y Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`. El paquete distribuye las fuentes y los registros; los objetos `.olean` y la caché `.lake` se excluyen del archivo de distribución.

La compilación actual de Preprint 1.0 incluye **150 módulos propios** y **23 módulos de dependencia activos**, y terminó correctamente con **3829 jobs**. Su registro es `../04_integrity/independent-replay/logs/aggregate-build.log`. La auditoría global abarca **3337 declaraciones**, de las cuales **2736 son teoremas y auxiliares de prueba**, y permite únicamente los tres axiomas estándar indicados en §1; su registro es `../04_integrity/independent-replay/logs/axiom-audit-1.log`. El recibo `../04_integrity/independent-replay/REBUILD_RECEIPT.json` registra las salidas y hashes. La verificación de fuentes comprobó **105 originales** —80 de OpenAI Math y 25 de Paper II— y el inventario activo completo.


R04 §8 documenta 28 modelos Certo y sus 28 replays, y pruebas finitas Python sobre 16 hosts. Esas cifras son registros históricos de ejecución, no teoremas nuevos de Lean. No se convierten en una afirmación de que Lean volvió a ejecutar Certo o enumeró aquellos hosts. R05 prueba las obligaciones generales —bolas, matching parcial, completación, caras, potencias reales, inversión de escala, factorización y fuente positiva necesaria— por su propia cadena formal.

## 14. Límites de la certificación

- **No se certifica S para todo `0<ρ<1`.** Se certifica la mitad de desplazamiento, suficiente para todos los extremos A/B enumerados.
- No se afirma dureza a error constante, ni uniformidad cuando `a` tiende a cero con el orden del grafo.
- No se resuelve la brecha entre error inversamente polinomial y error `O(1/log N)`.
- La optimalidad de parámetros no es una cota superior de complejidad PSD ni una barrera frente a otras construcciones o tests.
- La cara se prueba propia dentro de `P_M(H)`; no se afirma propiedad dentro de `P_PM(H)`.
- No se certifican prioridad, novedad editorial, impacto de publicación ni las preguntas OPEN de investigación.
- Los registros Certo/Python conservan su alcance finito e histórico; no se usan como sustitutos de pruebas Lean.

La revisión de las afirmaciones matemáticas utilizadas por A/B, sus corolarios PSD/LP y los límites explícitos de R04 no encontró una brecha matemática en los extremos compilados identificados aquí. El antiguo hueco de ensamblaje genérico de Lemma 2.1 se cerró mediante `GeneralCoreCoordinates.lean` y `GeneralCompletionTheorem.lean`; no queda supuesto como una interfaz de cara externa.
