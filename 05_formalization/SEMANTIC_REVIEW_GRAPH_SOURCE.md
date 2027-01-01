# Revisión semántica de los teoremas A/B y de la fuente desplazada

## Resultado y alcance

La lectura de las definiciones y de los enlaces finales no detectó una sustitución del politopo objetivo, una hipótesis que contenga la cota inferior buscada, una familia vacía o un cambio de los cuantificadores de precisión en los endpoints revisados. Las afirmaciones finales se refieren a matrices reales semidefinidas positivas y al politopo completo de matchings del grafo construido.

Esta revisión contrasta el significado de los enunciados y sus interfaces. La certificación del kernel, el inventario completo de dependencias y los hashes corresponden a los recibos de compilación y a la auditoría principal. No se añadió ninguna hipótesis ni se modificó ninguna prueba para efectuar esta revisión.

Rutas en este documento relativas a `formal/`, salvo indicación contraria.

## 1. El objeto objetivo es el politopo de todos los matchings

En `PSDHighGirth/MatchingPolytope.lean`, `IsMatching M` exige a lo sumo una arista incidente en cada vértice. `IsGraphMatching G M` añade que las aristas pertenecen a `G`. La definición `polytope G` toma la envolvente convexa de sus vectores de incidencia. No exige que el matching sea perfecto; el matching vacío también es un generador.

Los matchings perfectos intervienen como columnas concretas de una submatriz utilizada para demostrar dificultad. No reemplazan al cuerpo que se aproxima. En `RobustTransfer.host_test_factorization`, cada columna se incorpora a `polytope H` mediante `incidence_mem_polytope`; la validez del test se demuestra sobre todo el cuerpo exterior `(1 + ε) • polytope H` mediante `shiftedTest_nonneg_on_outer`.

`PaperII.extend_matchingPolytope` prueba además que la extensión por cero de la definición intrínseca del politopo de Edmonds coincide con este `polytope G`. Esto proporciona una segunda identificación explícita del cuerpo completo.

## 2. El modelo de lift es una sección e imagen afines del cono PSD real

`HasAffinePSDLift K q`, en `PSDHighGirth/AffineLiftTransfer.lean`, significa que existen un subespacio afín `L` de las matrices reales de tamaño `q × q` y un mapa afín `T` tales que

`T '' {X | X ∈ L ∧ X.PosSemidef} = K`.

`Matrix.PosSemidef` es el predicado real de Mathlib. No hay restricciones de rango uno, equivariancia, simetría de la formulación o condición de Slater entre las hipótesis de los teoremas A/B. El orden `q` es el tamaño de las matrices del lift, no la cantidad de entradas de una matriz ni el rango ordinario de una matriz de slack.

`affine_lift_finite_test_factorization` produce factores PSD de orden `q + 1` para evaluaciones de tests afines válidos. El bloque adicional es el escalar de `AffineTests.appendOne`. La prueba obtiene preimágenes PSD de puntos reales de `K` y usa la validez en la sección completa; no postula una factorización como parte de la definición de lift.

## 3. La matriz fuente es la matriz desplazada efectiva

En `PSDHighGirth/ShiftedMatchingModel.lean`,

`shiftedSlack ρ U M = (crossingCount U.1 M : ℝ) - 1 + ρ`.

Los tipos `OddCut n` y `PerfectMatching n` provienen de `OAI.Combinatorics.MatchingPSD.Model`: son subconjuntos impares y conjuntos de aristas ordenadas que cubren cada vértice exactamente una vez. `crossingCount` cuenta físicamente las aristas con un extremo a cada lado del corte.

`HasPSDFactors` es una factorización mediante matrices reales PSD con igualdad exacta de trazas. `shiftedPsdRank` es el ínfimo de los órdenes positivos de tales factorizaciones. La existencia de un orden admisible y la consecución del ínfimo se prueban mediante factores diagonales en `shifted_factor_orders_nonempty` y `shiftedPsdRank_attained`; la prueba de dificultad no explota un ínfimo de un conjunto vacío.

Para `ρ > 0`, `shiftedSlack_pos` prueba que todas las entradas son positivas. La prueba de la fuente utilizada por A/B trabaja con `ρ = 1/2`; no depende de entradas de slack nulas. Las filas complementarias se identifican por igualdad real de `crossingCount`, en `factors_iff_smallRows`.

## 4. La fuente S se cierra con objetos construidos internamente

`ShiftedRankSource.no_small_factors` supone una factorización pequeña exclusivamente para obtener una contradicción. Sus otras entradas son paridad, un umbral numérico y una comparación entre tamaños. La cota inferior no está oculta como campo de una estructura ni como hipótesis de un teorema final.

La cadena concreta inspeccionada es la siguiente:

1. `Expanders.exists_expanding_permutations` demuestra la existencia de las cien permutaciones mediante el conteo de cortes malos y una cota de densidad menor que uno. `ExpandingIncidence.exists_expanding_incidence` convierte esas permutaciones en incidencias reales.
2. `LocalAveraging.exists_uniform_channel_threshold` deriva varianza arbitrariamente pequeña desde la fórmula de traza y su límite uniforme. `concreteChannel` utiliza cortes de tamaño fijo, permutaciones y pesos definidos; demuestra masa uno, marginal uniforme y varianza. Los dominios de entrada y parámetros son finitos y no vacíos.
3. `ConcreteMatchingBridge.rowCut` produce un corte impar y `columnMatching` un matching perfecto. `support_crossing` prueba la igualdad del número de cruces en el soporte del canal. `pairing_exact` identifica la traza promedio con la función concreta de desacuerdos desplazados.
4. `SequenceApproximation.exists_sequence_pairing_approximation` construye una columna y cuadrados de funciones de grado acotado con error uniforme. `DegreeAtMost` significa anulación de los coeficientes de Fourier por encima del número de bloques indicado; no es un predicado definido mediante la conclusión deseada.
5. `ParitySystem.functional_square`, `functional_shift` y `functional_bound` certifican positividad en esos cuadrados, evaluación negativa de la función objetivo y cota de norma. `ApproximationObstruction.parity_obstruction` compara el error numérico y obtiene la contradicción.

`sourceCellSize = 4 * sourceRadius + 100` es una constante finita, independiente de `n`, elegida desde la existencia demostrada de un canal. `sourceExponent = 1 / (2 * sourceCellSize)` tiene positividad probada. Las constantes son grandes y no están optimizadas, pero la exponencialidad no se obtiene permitiendo que el tamaño de celda dependa de `n`.

`layout_size` y `sourceLayoutEquiv` contabilizan exactamente los bloques y los pares sobrantes para cada `n` par. `cellCount_large` impone los umbrales necesarios antes de aplicar el funcional. La existencia de los cortes y matchings no se basa en tipos vacíos.

## 5. Transferencia al grafo y tratamiento del bloque adicional

`MainBridge.exists_cubic_host_robust_transfer` obtiene el grafo de `Graph.exists_high_girth_cubic_family`. No recibe un host cúbico como entrada externa. El grafo contiene el selector, el ciclo exterior y los puentes protegidos; el matching del selector se completa con un matching real del exterior.

`HostEmbedding.host_crossingCount` y `hostCut_budget` suministran las igualdades y la validez exigidas por `RobustTransfer`. El resultado es `shiftedPsdRank n (1/2) ≤ q + 1`.

En A/B se utiliza `shifted_rank_gt_power`, que da la desigualdad estricta entera `2^cellCount < shiftedPsdRank`. Combinada con `shiftedPsdRank ≤ q + 1`, permite deducir `2^cellCount ≤ q`. Por tanto, la desaparición del `+1` en la cota final no es una simplificación indebida de una desigualdad débil.

`GirthAtLeast H g` cuantifica sobre todos los walks cerrados que son ciclos y exige longitud al menos `g`. La conectividad declarada exige que el subgrafo inducido tras borrar cualquier vértice sea conexo. Los órdenes de los hosts son al menos cuatro; estas propiedades no se están afirmando sobre grafos vacíos.

## 6. Cuantificadores y exponentes de A/B

`main_theorem_A a ha M` devuelve un host real de orden al menos `M`. La tasa es

`2 ^ (c * N ^ (min a 1 / 2) / sqrt (log N)) ≤ q`,

con `c = robustExponentConstant > 0` independiente de `a`. La precisión del cuerpo exterior es exactamente `N^(-a)`. El logaritmo es natural; la cota de girth utiliza `log N / log 2 - 1`.

`PSDHighGirth.balanced_family_on_source`, en `BalancedFamily.lean`, refuerza la selección: para cada `b ∈ (0,1]` y cada orden fuente par suficientemente grande, elige un grafo antes de cuantificar sobre todos los `a ≥ b`. En particular, `b = 1` da una misma elección para todos los `a ≥ 1`.

En B, `MainTheoremB.commonHost k` se elige desde `host_exists k`, que no contiene `a`. Los parámetros son `familySource k = 2^(k+4)` y `familyGirth k = (k+4)^2`. `family_order_bounds` prueba `2^g ≤ N ≤ 2^(g+1)` y `family_unbounded` demuestra órdenes no acotados.

`MainTheoremB.universal_family` fija la familia y la constante positiva antes de cuantificar sobre `a > 0`; solamente el umbral depende de `a`. Su tasa es

`2 ^ (c * 2 ^ sqrt (log N / log 2)) ≤ q`.

`SuperpolynomialFamily.every_polynomial_lower_bound` certifica además que, para cada potencia real fija `d ≥ 0`, todo índice suficientemente grande satisface `N^d ≤ q`. La propiedad superpolinomial no descansa solo en una descripción verbal de la tasa.

## 7. Coordenadas intrínsecas y corolario Paper II

`PaperII.matrixPowerVectors` usa una matriz real hermitiana `A`, la condición efectiva `(I + A).PosSemidef`, soporte en las aristas y coordenadas `|A_ij|^r`. El soporte fuerza también la diagonal cero. `matrix_power_convexHull_eq` identifica su envolvente convexa con el politopo completo para `r ≥ 2` y girth al menos cuatro; la identidad no figura como hipótesis.

`PaperII.extendEdges` es lineal y completa con ceros las coordenadas que no son aristas. `PaperIIIntrinsic.intrinsic_matching_approximation` y `intrinsic_powered_approximation` transportan un lift de orden `q` y las dos inclusiones mediante ese mapa, preservando el mismo `q` y el mismo `ε`.

`PaperTheorems.main_theorem_A_intrinsic` y `main_theorem_B_intrinsic` aplican las cotas inferiores ya demostradas a este transporte. Así la dificultad no está limitada a una formulación con coordenadas adicionales para no aristas.

## 8. Límites exactos del alcance certificado

- La fuente exponencial cerrada aquí es `fixed_half_exponential`, con desplazamiento `1/2`. No se debe anunciar una certificación de todos los `ρ ∈ (0,1)` a partir de ese endpoint. El desplazamiento fijo cubre A/B.
- Los hosts tienen órdenes no acotados, y la familia equilibrada cubre todo orden fuente par suficientemente grande. No se afirma la existencia con cada orden final arbitrario `N`.
- B cubre toda precisión inversamente polinomial fija `N^(-a)`, `a > 0`. No afirma dificultad para un error relativo positivo constante.
- `ParameterOptimality.valid_tests_parameter_bounds` demuestra una limitación del parámetro fuente dentro del selector espaciado y de estos tests de filas pequeñas. No es una cota superior universal para la complejidad de lifts PSD ni una optimalidad entre todas las posibles reducciones.
- Los axiomas lógicos estándar de Lean y la biblioteca fijada no son hipótesis matemáticas externas del paper. La auditoría de axiomas sigue siendo necesaria para distinguir ambas nociones.

## 9. Refuerzo finito de la completación

Se añadieron y compilaron `Graph/CompletionSteps.lean` y `Graph/SelectorCompletionTrace.lean`. `AugmentationStep` tiene constructores para una inserción real y para el reruteo real que borra una arista del matching y añade dos. `completion_trace` devuelve todos los estados, conserva el invariante de protección y girth, y registra incremento exactamente dos en el número de vértices cubiertos.

`selector_completion_trace` instancia esa cadena en el selector concreto con exactamente

`(Parameters.deficit n g + 2^g - 4) / 2`

transiciones y estado final cúbico. El conteo inicial se demuestra en `exterior_protected_deficit`; no se declara simplemente un número de pasos sin una cadena que lo realice.

Recibos: `completion-steps-final-build.log` y `selector-completion-trace-build.log`, en el directorio padre de `formal/`. El último build terminó correctamente con 2359 jobs y las consultas de axiomas de los endpoints mostraron únicamente `propext`, `Classical.choice` y `Quot.sound`.

## Nota editorial comunicada al integrador

Durante la revisión, el comentario inicial de `MainBridge.lean` decía todavía que la cota fuente estaba pendiente. La prueba ya está en `ShiftedRankSource.lean`; se comunicó al integrador para actualizar el comentario. No afecta al enunciado ni a las dependencias lógicas.
