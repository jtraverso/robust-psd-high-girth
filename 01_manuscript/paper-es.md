# Complejidad PSD robusta en grafos cúbicos de cintura grande

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
ORCID: [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)  
**Preprint 1.0 · 1 de enero de 2027**  
<https://doi.org/10.5281/zenodo.25880075> · <https://github.com/jtraverso/robust-psd-high-girth>

## Resumen

Existen grafos simples, cúbicos y 2-conexos por vértices, de orden $N$ y
cintura al menos $\log_2N-1$, cuyos politopos de emparejamientos siguen
siendo difíciles de representar mediante levantamientos semidefinidos
bajo aproximación multiplicativa. Con error relativo $1/N$, todo
levantamiento afín semidefinido positivo real tiene orden matricial al menos
$2^{\Omega(\sqrt{N/\log N})}$. Más generalmente, para cada $a>0$ fijo
puede elegirse una familia con cota inferior
$2^{\Omega(N^{\min\{a,1\}/2}/\sqrt{\log N})}$ a error $N^{-a}$.
La construcción principal completa un grafo 2-conexo de grados dos o tres
y orden $N_0$ hasta un grafo cúbico de orden exactamente $N_0+2^g$,
preservando cintura al menos $g$ y una copia expuesta de su politopo de
emparejamientos perfectos. Las filas de cortes impares complementarios
dan un presupuesto exacto de aproximación, y un lema de tests afines
finitos trata levantamientos arbitrarios sin hipótesis de factibilidad
estricta. La cota inferior utiliza el teorema de OpenAI sobre matrices de
emparejamientos con desplazamiento positivo. Una segunda familia, independiente
de $a$, da una cota superpolinomial para toda precisión inversamente
polinomial fija; una familia común más rápida alcanza
$2^{N^{1/(2\log_2\log_2N)}}$.
Las conclusiones se transfieren a las imágenes PSD dispersas potenciadas
mediante su identidad con el politopo de emparejamientos. Una relajación
lineal de tamaño lineal y error $O(1/\log N)$ permite comparar a una
precisión más gruesa. El complemento Lean verifica los enunciados demostrados,
incluido el teorema fuente para el desplazamiento requerido y su consecuencia,
atribuida a OpenAI, de orden matricial exponencial para levantamientos
PSD afines exactos del politopo ordinario de emparejamientos perfectos del
grafo completo.

**Clasificación Matemática 2020.**
Primarias 90C22, 05C70; secundarias 05C38, 52B12, 68V20.

**Palabras clave.**
Rango semidefinido positivo; complejidad de extensión; politopo de emparejamientos;
grafo cúbico; cintura; aproximación; Lean.

## 1. Introducción y resultados principales

Un grafo puede tener pocas aristas incidentes en cada vértice y no contener
ciclos cortos, mientras la envolvente convexa de sus emparejamientos requiere
una representación semidefinida de gran tamaño. La pregunta aquí es
cuantitativa: ¿cuánta dificultad subsiste bajo una pequeña dilatación
multiplicativa del politopo?

Para un grafo simple finito $H$, sea


$$
P_M(H)=\operatorname{conv}\{\chi^M:M\text{ es un emparejamiento de }H\}.
$$


Una aproximación con error relativo $\varepsilon\ge0$ es un conjunto $K$ con


$$
P_M(H)\subseteq K\subseteq(1+\varepsilon)P_M(H).
\tag{1.1}
$$


La dilatación tiene centro en el origen. Denotamos por
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)$ el menor orden matricial de un
levantamiento PSD afín real de $K$; la definición precisa aparece en
la Sección 2. Tanto el conjunto aproximante como el
levantamiento pueden ser asimétricos. En todo el artículo, *2-conexo*
significa 2-conexo por vértices: tiene al menos tres vértices y permanece
conexo tras eliminar cualquiera de ellos.

**Teorema 1.1 (Precisión de orden inverso).** 
Existe una constante $c>0$ y una familia de grafos finitos simples, cúbicos
y 2-conexos $H_n$, de órdenes $N_n\to\infty$, tales que


$$
\operatorname{girth}(H_n)\ge\log_2N_n-1
$$


y, para todo conjunto $K_n\subseteq\mathbb R^{E(H_n)}$,


$$
P_M(H_n)\subseteq K_n\subseteq
\left(1+\frac1{N_n}\right)P_M(H_n)
\quad\Longrightarrow\quad
\boxed{\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_n)
\ge2^{\,c\sqrt{N_n/\log N_n}}.}
$$



En los mismos grafos, las desigualdades ordinarias de grado proporcionan
una aproximación exterior de $5N_n/2$ desigualdades lineales y error
relativo $O(1/\log N_n)$. Las cotas PSD de los
Teoremas 1.1–1.4 se refieren a una precisión
estrictamente más fina. La Tabla 1 resume las familias y esta
comparación; la Proposición 7.2 prueba la garantía de la
relajación de grado.

Aquí y en adelante, $\log$ es el logaritmo natural. Cambiar su base solo
modifica la constante positiva del exponente. Los grafos pueden indexarse
por todos los órdenes fuente pares $n$ suficientemente grandes; sus
órdenes $N_n$ no necesitan recorrer todos los enteros.

**Teorema 1.2 (Toda precisión inversamente polinomial prescrita).** 
Existe una constante $c>0$ tal que, para cada $a>0$ fijo, existe una
familia de grafos simples finitos, cúbicos y 2-conexos $H_n$, de órdenes
$N_n\to\infty$ y cintura al menos $\log_2N_n-1$, tal que


$$
P_M(H_n)\subseteq K_n\subseteq(1+N_n^{-a})P_M(H_n)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_n)
\ge
2^{\,c\,N_n^{\min\{a,1\}/2}/\sqrt{\log N_n}}.
\tag{1.2}
$$


La constante $c$ es independiente de $a$, y la cota es uniforme
sobre todos los $K_n$ admisibles. La familia y el orden inicial pueden
depender de $a$.
La familia elegida para $a=1$ sirve para todo $a\ge1$.

El Teorema 1.1 es el caso $a=1$. Otra elección de
parámetros da una familia común a todos los exponentes positivos de precisión.

**Teorema 1.3 (Una familia para todos los exponentes fijos).** 
Existe una familia de grafos simples finitos, cúbicos y 2-conexos $J_k$,
independiente de $a$, de órdenes $V_k\to\infty$ y cintura al menos
$\log_2V_k-1$, tal que, para todo $a>0$ fijo y todo $k$ suficientemente grande,


$$
P_M(J_k)\subseteq K_k\subseteq(1+V_k^{-a})P_M(J_k)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_k)
\ge2^{\,c_0\,2^{\sqrt{\log_2V_k}}}
\tag{1.3}
$$


para una constante $c_0>0$ independiente de $a$.
El umbral en $k$ puede depender de $a$.

La tasa de (1.3) es superpolinomial en $V_k$.
La diferencia entre las familias prescrita y común está en el orden de los
cuantificadores: el Teorema 1.2 ajusta los grafos a una precisión
elegida; el Teorema 1.3 elige primero los grafos.

Un crecimiento más lento del parámetro de cintura mejora la tasa común
con el mismo orden de cuantificadores.

**Teorema 1.4 (Una familia común más rápida).** 
Existe una familia de grafos simples finitos, cúbicos y 2-conexos $F_k$,
independiente de $a$, de órdenes $W_k\to\infty$ y cintura al menos
$\log_2W_k-1$, tal que, para cada $a>0$ fijo y todo $k$ suficientemente grande,


$$
P_M(F_k)\subseteq K_k\subseteq(1+W_k^{-a})P_M(F_k)
\quad\Longrightarrow\quad
\boxed{\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K_k)
\ge2^{\,W_k^{1/(2\log_2\log_2W_k)}}.}
$$


Solo el umbral en $k$ puede depender de $a$.

**Tabla 1. Cotas inferiores demostradas. Todas las familias son cúbicas y 2-conexas. Las cuatro primeras filas exigen cintura logarítmica; la última fija una cintura objetivo $g\ge4$.**

| Error relativo | Elección de familia | Cota inferior del orden |
| --- | --- | --- |
| $N^{-a}$, $0<a<1$ | Depende de $a$ | $2^{\Omega(N^{a/2}/\sqrt{\log N})}$ |
| $N^{-a}$, $a\ge1$ | Una familia para $a\ge1$ | $2^{\Omega(\sqrt{N/\log N})}$ |
| $N^{-a}$, todo $a>0$ fijo | Familia común | $2^{\Omega(2^{\sqrt{\log_2N}})}$ |
| $N^{-a}$, todo $a>0$ fijo | Familia común más rápida | $2^{\,N^{1/(2\log_2\log_2N)}}$ |
| $1/N$, $g\ge4$ fijo | Depende de $g$ | $2^{\Omega_g(\sqrt N)}$ |

Para comparar, cada familia de cintura logarítmica admite una relajación
de grado de $5N/2$ desigualdades lineales y error $O(1/\log N)$.
Esta es una garantía de aproximación exterior a una precisión más gruesa,
no una cota inferior de la última columna.

### 1.1. Construcción y esquema de la demostración

Se parte de la matriz de cortes impares frente a emparejamientos perfectos
de un grafo completo. Su versión desplazada positivamente tiene rango PSD
exponencial por el teorema de OpenAI [9]. Se fija el
desplazamiento en $1/2$.

Cada vértice del grafo completo se sustituye por un camino impar con puertos
equiespaciados. Un emparejamiento perfecto elige exactamente un puerto de
cada camino. Esta reducción por paridad es clásica; sus antecedentes se
discuten en la Sección 3. El núcleo resultante tiene
grado máximo tres, cintura grande y orden $\Theta(n^2g)$.
En cintura logarítmica, este costo del selector aporta el denominador
$\sqrt{\log N}$ al exponente principal. Al fijar la cintura objetivo,
se obtiene la tasa más fuerte $2^{\Omega_g(\sqrt N)}$ a error $1/N$;
el Corolario 6.3 explicita la distinción.

El paso estructural principal completa el núcleo usando un solo ciclo
exterior. Para orden $N_0$ y cintura objetivo $g$, el grafo completado
tiene exactamente


$$
N=N_0+2^g
$$


vértices. Las aristas protegidas preservan la conectividad y un emparejamiento
fijo. Un argumento de vértices distantes permite completar los déficits
de grado sin crear ciclos cortos. La Sección 4 demuestra
el lema general de completación.

Un conjunto aproximante no necesita preservar una cara expuesta del
politopo exacto. Por ello la transferencia usa funciones afines no
negativas en todo el conjunto aproximante. Sus valores sobre los
emparejamientos perfectos seleccionados son exactamente la misma matriz
desplazada. Los cortes impares complementarios reducen el mayor coeficiente
del presupuesto de error en un factor que se aproxima a dos.
La Sección 5 demuestra la transferencia, incluido el
bloque escalar adicional requerido para levantamientos afines arbitrarios.

Finalmente, equilibrar el núcleo y el ciclo exterior da


$$
N^{\min\{a,1\}}=\Theta_a(n^2\log N).
$$


Al sustituir en la cota exponencial fuente se obtiene el
Teorema 1.2. Una escala cuadrática de cintura da el
Teorema 1.3; la elección $g=h\lceil\log_2 h\rceil$,
con $h=k+8$, da el Teorema 1.4.
Estos argumentos de parámetros ocupan la Sección 6.

### 1.2. Relación con imágenes PSD dispersas

Para un grafo $H$, sea $\mathcal Q_r(H)$ el conjunto de vectores de
potencias $r$-ésimas de los valores absolutos de las entradas de arista
de matrices reales simétricas $Y$ soportadas en $H$, con diagonal nula
y $I+Y\succeq0$. El Artículo II [13] demuestra


$$
\operatorname{conv}\mathcal Q_r(H)=P_M(H)
\qquad(H\text{ libre de triángulos},\ r\ge2).
$$


Las familias anteriores son libres de triángulos. Las mismas cotas
se aplican entonces a aproximaciones multiplicativas de las envolventes
convexas de estas imágenes PSD dispersas, en sus coordenadas de arista
originales.

La identidad se refiere a una imagen no lineal de un conjunto PSD. Por
sí sola no proporciona un levantamiento PSD afín pequeño de su envolvente.
Aquí se aprecia la distinción: las desigualdades de grado dan una
relajación de tamaño lineal a error $O(1/\log N)$, pero las precisiones
más finas de la Tabla 1 exigen levantamientos PSD mucho mayores.
La Sección 7 precisa ambas afirmaciones.

### 1.3. La cota fuente y la pregunta histórica sobre SDP

Antes de aplicar la construcción de grafos, el teorema fuente implica
que todo levantamiento PSD afín real exacto del politopo de emparejamientos
perfectos del grafo completo tiene orden matricial exponencial.
El Corolario 2.2 explicita esta implicación.
Rothvoß demostró la cota lineal no restringida correspondiente y dejó
abierta expresamente la pregunta de SDP de tamaño polinomial
[12, Sección 4.1]. La pregunta más fuerte de una cota SDP
exponencial también figura en [8, Sección 1.1].
Una cota separada para SDP con simetría que actúa permutando coordenadas
de los factores [2] no abarca levantamientos afines PSD
arbitrarios.

El manuscrito fuente de OpenAI enuncia el teorema exponencial de desplazamiento
positivo y su consecuencia para levantamientos exactos
[9, Teorema 1.1 y Corolario 1.2]. Ambos enunciados
conservan aquí esa atribución. Los enunciados Lean seleccionados de la fuente
establecen rango sin desplazamiento y crecimiento de levantamientos exactos
superpolinomiales [10]; eso ya excluye tamaño polinomial
exacto. La formalización fuente local adicional prueba el crecimiento
exponencial para desplazamiento positivo fijo $1/2$.
La diferencia está en la fuerza y robustez de la cota fuente, no meramente
en excluir tamaño polinomial.

La colección OpenAI describe investigación producida por modelos en distintas
etapas de verificación [11]. Se distinguen por ello
el enunciado escrito, el alcance formal seleccionado de la fuente y la
prueba formal local. La Sección 8 documenta la
reproducción; el Apéndice A describe la prueba local.
Una recompilación local limpia no es una revisión matemática externa ni
una determinación independiente de prioridad.

### 1.4. Atribución y alcance formal

Las factorizaciones por matrices semidefinidas positivas dan la conexión
estándar entre levantamientos cónicos y complejidad de extensión
[7]. La cota fundamental de rango de la matriz
desplazada se atribuye a OpenAI [9]. La reducción por
caminos de paridad y la identidad de PSD dispersa se usan también con su
atribución original. Los enunciados demostrados más adelante conciernen
a la completación aditiva, la transferencia robusta y las cotas resultantes
de tamaño y precisión.

El complemento Lean cubre los enunciados presentados como demostrados,
incluidas las construcciones de grafos, interfaces afines, parámetros
cuantitativos y corolarios de imágenes potenciadas. Contiene además una
prueba del teorema fuente para desplazamiento fijo $1/2$.
Los detalles de formalización y reproducibilidad se concentran en la
Sección 8. Todas las conclusiones se refieren al tamaño
de una representación exacta de $K$; no afirman dificultad del problema
de emparejamiento de peso máximo.

## 2. Politopos de emparejamientos y levantamientos PSD afines

Todos los grafos son finitos, simples y no dirigidos. Para $G=(V,E)$ y
$U\subseteq V$, denotamos por $E_G[U]$ las aristas con ambos extremos
en $U$, y por $\delta_G(U)$ las que tienen exactamente un extremo en
$U$. Para $x\in\mathbb R^E$ y $F\subseteq E$, sea $x(F)=\sum_{e\in F}x_e$.
Un emparejamiento perfecto cubre todo vértice. Su politopo es


$$
P_{\mathrm{PM}}(G)=\operatorname{conv}\{\chi^m:m\text{ es un emparejamiento perfecto de }G\}.
$$


El politopo completo de emparejamientos $P_M(G)$ incluye el emparejamiento
vacío. La cintura de un grafo acíclico se toma igual a infinito.

Sea $\mathbb S^q$ el espacio de matrices reales simétricas $q\times q$
y $\mathbb S_+^q$ su cono semidefinido positivo. Un *levantamiento PSD afín
de orden $q$* de $K\subseteq\mathbb R^d$ es una representación


$$
K=\pi(\mathcal L\cap\mathbb S_+^q),
\tag{2.1}
$$


donde $\mathcal L\subseteq\mathbb S^q$ es afín y
$\pi:\mathbb S^q\to\mathbb R^d$ es afín. La complejidad
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)$ es el menor $q$ posible,
o infinito si no existe levantamiento finito. Mide el orden matricial,
no el número de entradas escalares. Varios bloques PSD se pueden combinar
en una matriz diagonal por bloques, de orden igual a la suma de sus órdenes.

No se impone condición de propiedad ni de factibilidad estricta en
(2.1). El conjunto $K$ no necesita ser poliédrico ni cerrado.
Para las cotas inferiores, basta acotar todo orden $q$ de una representación
así. Esta es la forma de los enunciados Lean.
No se necesita una hipótesis separada de convexidad de $K$: un levantamiento
PSD afín tiene imagen convexa, y un conjunto sin levantamiento finito tiene
complejidad infinita por definición.

El rango PSD real de una matriz finita no negativa $A=(A_{ij})$ es el menor
$r$ para el cual existen $P_i,Q_j\in\mathbb S_+^r$ con


$$
A_{ij}=\operatorname{tr}(P_iQ_j).
$$


No hay otras restricciones sobre los factores de fila y columna.

**Teorema 2.1 (Fuente de emparejamientos con desplazamiento fijo, OpenAI).** 
Para $n$ par, sean $\mathcal O_n$ todos los subconjuntos impares de
$V(K_n)$ y $\mathcal M_n$ todos los emparejamientos perfectos de $K_n$.
Defínase


$$
A_n(\rho)_{S,m}=|m\cap\delta_{K_n}(S)|-1+\rho.
\tag{2.2}
$$


Existe una constante $\beta>0$ tal que


$$
\operatorname{rank}_{\mathrm{psd}} A_n(1/2)\ge2^{\beta n}
$$


para todo $n$ par suficientemente grande.

Es la especialización $\rho=1/2$ de
[9, Teorema 1.1]. Esa fuente demuestra la cota para
cada $0<\rho<1$ fijo, con un umbral que puede depender de $\rho$.
Aquí solo se utiliza el enunciado de desplazamiento fijo mostrado.
La Sección 8 describe su prueba interna en Lean
y su formulación directa en términos de factores PSD arbitrarios.

Se usarán repetidamente dos observaciones elementales. Si $m$ es un
emparejamiento perfecto, contar sus extremos en $U$ da


$$
2|m\cap E_G[U]|+|m\cap\delta_G(U)|=|U|.
\tag{2.3}
$$


Si $U$ es impar, todo emparejamiento $M$, perfecto o no, satisface


$$
2|M\cap E_G[U]|\le |U|-1.
\tag{2.4}
$$


La última desigualdad se extiende al politopo completo de emparejamientos
por convexidad. Su validez no requiere la descripción completa del politopo.

**Corolario 2.2 (Politopos exactos de emparejamientos perfectos).** 
Existen constantes absolutas $c>0$ y $n_0$ tales que, para cada $n\ge n_0$
par,


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(P_{\mathrm{PM}}(K_n))\ge2^{cn}.
$$


No hay restricción de simetría del levantamiento.

**Demostración.** 
Para todo conjunto impar $S\subseteq V(K_n)$, el funcional afín


$$
f_S(x)=|S|-1+\tfrac12-2x(E_{K_n}[S])
$$


es no negativo en $P_{\mathrm{PM}}(K_n)$: un emparejamiento usa a lo sumo
$(|S|-1)/2$ aristas internas. Sobre un vector de incidencia de un
emparejamiento perfecto, el conteo de extremos da


$$
f_S(\chi^m)=|m\cap\delta_{K_n}(S)|-1+\tfrac12.
$$


Así, un levantamiento de orden $q$ da una factorización PSD de $A_n(1/2)$
de orden $q+1$, por el Lema 5.2 de más adelante.
Por el Teorema 2.1,
$q\ge2^{\beta n}-1\ge2^{\beta n/2}$ para $n$ par suficientemente grande.
Tómese $c=\beta/2$.
 $\square$

Esta consecuencia para levantamientos exactos ya se enuncia en
[9, Corolario 1.2]. Aquí explicita la fuerza del
resultado fuente y el alcance de la formalización local de desplazamiento
fijo. Las restricciones sobre grafos y las cotas de aproximación de la
Sección 1 requieren las construcciones adicionales
que siguen.

## 3. Selectores mediante caminos impares

Sustituir un vértice por un camino impar con puertos de una sola clase de
paridad es una reducción clásica de emparejamientos. Bampis, Giannakos,
Karzanov, Manoussakis y Milis [1, Sección 1, paso T2]
usan esa sustitución para reducir grado. Demaine, Karntikoon y
Pitimanaaree [4, Sección 3.3]
dan una versión espaciada con extensión única de emparejamientos perfectos.
La construcción siguiente usa el mismo mecanismo de paridad con espaciado
variable para controlar la cintura.

Fijemos un entero par $n\ge4$ y un entero $t\ge1$.
Se sustituye cada vértice $i$ de $K_n$ por un camino $P_i$ de orden impar


$$
L=2t(n-2)+1.
\tag{3.1}
$$


Se numeran sus vértices de $1$ a $L$. Los puertos son


$$
1,\ 1+2t,\ 1+4t,\ \ldots,\ 1+2t(n-2).
$$


Se asignan biyectivamente estos $n-1$ puertos a los otros vértices de $K_n$.
Para cada arista base $ij$, se une el puerto de $P_i$ asignado a $j$
con el puerto de $P_j$ asignado a $i$. Estas aristas se llaman externas,
y las aristas de los caminos, internas. Sea $G_{n,t}$ el núcleo resultante.

![Figura 1](figures-md/selector-es.svg)

*Figura 1. Un selector para $n=4$, $t=2$ y $L=9$. Los tres puertos están en las posiciones $1,5,9$. Si se elige la arista externa de emparejamiento del puerto $5$, los dos caminos pares restantes tienen los emparejamientos internos únicos mostrados en azul. Las aristas grises finas permanecen en el grafo; las externas punteadas no se eligen.*

**Lema 3.1 (Geometría del núcleo y emparejamientos perfectos).** 
El grafo $G_{n,t}$ es simple y 2-conexo, tiene grados dos o tres y satisface


$$
|V(G_{n,t})|=nL,\qquad
\operatorname{girth}(G_{n,t})\ge6t+3.
\tag{3.2}
$$


Sus emparejamientos perfectos están en biyección con los de $K_n$
al retener las aristas externas. Cada emparejamiento perfecto base tiene
exactamente una extensión.
El número de vértices de grado dos es


$$
d=nL-n(n-3),
\qquad
2d-nL=n\bigl(2(t-1)(n-2)+3\bigr)>0.
\tag{3.3}
$$


En particular, $nL$ y $d$ son pares y $d\ge2$.

**Demostración.** 
Cada puerto extremo tiene un vecino del camino y uno externo.
Cada puerto interno tiene dos vecinos del camino y uno externo.
Cada vértice que no es puerto tiene dos vecinos del camino. Hay, por tanto,
$n-3$ vértices de grado tres en cada selector, lo que demuestra el conteo
y (3.3). La paridad y la cota inferior se deducen de
que $n$ es par.

Elimínese un vértice de un selector. Los otros selectores permanecen
conectados mediante el grafo completo sobre sus vértices base.
Cada componente restante no vacía del selector afectado contiene un
puerto extremo original y, por tanto, una arista externa a un selector
intacto. El grafo tras la eliminación es conexo.

Un ciclo no puede estar contenido en un selector, pues este es un camino.
Usa al menos tres aristas externas: una no permite regresar al selector
inicial, y dos exigirían dos aristas externas distintas entre el mismo par
de selectores. Entre aristas externas sucesivas, un ciclo recorre dos
puertos distintos de un selector, a distancia al menos $2t$.
Su longitud es, en consecuencia, al menos $3(2t+1)$.

Todo vértice de posición par del selector tiene solo vecinos internos,
todos en posiciones impares. En un emparejamiento perfecto, todos los
vértices pares deben emparejarse internamente. Hay un vértice impar más
que pares. Exactamente un vértice impar se empareja externamente.
Las aristas externas forman entonces un emparejamiento perfecto de $K_n$.
Recíprocamente, el puerto externo elegido deja dos caminos pares,
cada uno con su emparejamiento perfecto único.
 $\square$

**Corolario 3.2 (Correspondencia afín).** 
La proyección sobre las aristas externas es un isomorfismo afín


$$
P_{\mathrm{PM}}(G_{n,t})\cong P_{\mathrm{PM}}(K_n).
$$



**Demostración.** 
La inversa sobre los vértices de emparejamiento perfecto es afín en las
coordenadas de arista base. Para verlo explícitamente, sea $z_k$ la suma
de las coordenadas externas en puertos de posiciones a lo sumo $k$, para
una arista de camino $k(k+1)$. Su coordenada interna es $1-z_k$ si
$k$ es impar y $z_k$ si $k$ es par. En un emparejamiento perfecto,
$z_k$ indica si el puerto seleccionado está en $k$ o a su izquierda.
Estas fórmulas extienden afínmente la inversa a la envolvente convexa.
Ambas composiciones son la identidad sobre los emparejamientos perfectos
generadores y, por tanto, en los dos politopos.
 $\square$

Para cintura objetivo entera $g\ge4$, se usa el menor espaciado permitido
por la estimación (3.2):


$$
t(g)=\max\left\{1,\left\lceil\frac{g-3}{6}\right\rceil\right\}.
\tag{3.4}
$$


En adelante, sea


$$
L(g)=2t(g)(n-2)+1,\qquad N_0(g)=nL(g).
\tag{3.5}
$$


Se omite la dependencia de $n$ cuando está fijado.

**Lema 3.3 (Cotas del tamaño del selector).** 
Para $g\ge4$ y $n\ge4$,


$$
\frac g9\le t(g)\le\frac g4,
\qquad
\boxed{\frac{n^2g}{9}\le N_0(g)\le\frac{n^2g}{2}.}
$$


Las funciones $t(g)$ y $N_0(g)$ son no decrecientes.

**Demostración.** 
La condición de espaciado da $g\le6t+3\le9t$.
Para $g\ge4$ entero,


$$
t(g)=\left\lfloor\frac{g+2}{6}\right\rfloor
\le\frac{g+2}{6}\le\frac g4.
$$


Como $n-2\ge n/2$,


$$
N_0=n\bigl(2t(n-2)+1\bigr)\ge n^2t\ge n^2g/9.
$$


Para la cota superior,


$$
N_0\le n\bigl((g/2)(n-2)+1\bigr)
=n^2g/2-n(g-1)\le n^2g/2.
$$


La monotonía se sigue directamente de (3.4).
 $\square$

## 4. Completación cúbica aditiva

El resultado siguiente es independiente de la construcción de selectores.
Su operación de aumento usa la idea clásica de intercambio de aristas
distantes de Erdős y Sachs [6, demostración del Satz 1].
El núcleo protegido y un solo ciclo exterior preservan la estructura
adicional necesaria para la inclusión de la cara de emparejamientos.

**Teorema 4.1 (Completación aditiva).** 
Sea $G$ un grafo finito simple 2-conexo de orden par $N_0$, con grados
dos o tres y cintura al menos un entero $g\ge4$. Supóngase que al menos
dos vértices tienen grado dos. Entonces $G$ es subgrafo de un grafo
finito simple cúbico y 2-conexo $H$ que satisface


$$
\boxed{|V(H)|=N_0+2^g,\qquad \operatorname{girth}(H)\ge g.}
\tag{4.1}
$$


Existe un emparejamiento perfecto fijo $P_0$ sobre los vértices nuevos,
tal que cada emparejamiento perfecto $m$ de $G$ se extiende a $m\cup P_0$
en $H$. Si $G$ tiene un emparejamiento perfecto, entonces $P_{\mathrm{PM}}(G)$
es afínmente isomorfo a una cara expuesta tanto de $P_{\mathrm{PM}}(H)$ como de
$P_M(H)$.

El núcleo no necesita ser inducido en $H$. En particular, se pueden
añadir aristas entre vértices del núcleo. Los emparejamientos incluidos
fijos no usan ninguna de esas aristas nuevas.

### 4.1. Aristas protegidas

Sea $m=2^g$. Se añade un ciclo disjunto $C_m$ con vértices opuestos
$p,q$. Se eligen vértices distintos $u,v$ de grado dos de $G$
y se añaden $up$ y $vq$. Se llama $B$ a este grafo generador.
Todas las aristas de $B$ serán *protegidas*: ninguna operación
posterior las elimina.

El grafo $B$ es 2-conexo. Tras eliminar un vértice del núcleo, este
permanece conexo y sobrevive al menos un enlace. Tras eliminar un vértice
exterior, el ciclo restante es un camino y sobrevive al menos un enlace.
En ambos casos el grafo restante completo es conexo.

El grafo $B$ también tiene cintura al menos $g$. Un ciclo dentro del
núcleo ya tiene esa longitud. El ciclo exterior tiene longitud $m\ge g$.
Todo ciclo que use un enlace usa ambos y recorre un arco exterior
de $p$ a $q$ de longitud $m/2\ge g$.
Fijamos un emparejamiento perfecto alternado $P_0$ de $C_m$.

![Figura 2](figures-md/reservoir-es.svg)

*Figura 2. Esquema del grafo generador protegido. La región sombreada representa el núcleo completo, no un solo ciclo. Los vértices deficientes distintos $u,v$ se unen a vértices opuestos $p,q$ de un ciclo exterior. Cada arco exterior de $p$ a $q$ tiene $2^{g-1}$ aristas. Todas las aristas del núcleo, enlaces y ciclo sobreviven a cada aumento.*

Sea $W$ el conjunto de vértices de grado protegido dos. Las aristas
adicionales siempre formarán un emparejamiento $R$ sobre $W$, disjunto
de las aristas protegidas. El grafo actual es


$$
J=B\cup R.
$$


Un vértice de $W$ no cubierto por $R$ se llama deficiente.
Su grado actual es dos; todos los demás vértices tienen grado tres.

### 4.2. Siempre existe un vértice distante

**Lema 4.2 (Conteo de vértices distantes).** 
Supóngase que $J=B\cup R$ es simple y tiene cintura al menos $g$,
y sean $a,b$ vértices deficientes distintos. Existe un vértice exterior
$w\notin\{p,q\}$ con


$$
\operatorname{dist}_J(a,w)\ge g-1,
$$


tal que, si $w$ tiene pareja $y$ en $R$, entonces


$$
\operatorname{dist}_J(b,y)\ge g-1.
$$



**Demostración.** 
Sea $B_J(z,r)$ una bola cerrada del grafo. En un centro de grado dos,
el grado máximo tres da la cota de búsqueda en anchura


$$
|B_J(z,r)|\le1+2+2^2+\cdots+2^r=2^{r+1}-1.
\tag{4.2}
$$


Las colisiones de caminos de búsqueda solo disminuyen la cota.
Para un conjunto de vértices $T$, sea


$$
R(T)=\{y:xy\in R\text{ para algún }x\in T\}.
$$


La aplicación que asigna parejas es inyectiva en los vértices cubiertos.
Como $b$ pertenece a su propia bola y no está cubierto,


$$
|R(B_J(b,g-2))|
\le |B_J(b,g-2)|-1
\le 2^{g-1}-2.
$$


Por tanto, el conjunto prohibido


$$
F=B_J(a,g-2)\cup R(B_J(b,g-2))\cup\{p,q\}
$$


satisface


$$
|F|\le(2^{g-1}-1)+(2^{g-1}-2)+2=2^g-1.
$$


El ciclo exterior tiene $2^g$ vértices, por lo que contiene
$w\notin F$. Las dos condiciones de distancia son precisamente
las dos exclusiones de bolas.
 $\square$

La ausencia del centro $b$ en la imagen por el emparejamiento aporta
una unidad de holgura en el conteo estricto. No se exige que los
conjuntos prohibidos sean disjuntos.

### 4.3. Aumento seguro

**Lema 4.3 (Un aumento).** 
Bajo las hipótesis del Lema 4.2, puede sustituirse $R$
por un emparejamiento $R'$ que cubre exactamente dos vértices adicionales,
retiene todas las aristas protegidas en $B\cup R'$ y preserva la
simplicidad y la cintura al menos $g$.

**Demostración.** 
Elíjase $w$ como en el Lema 4.2. Si $w$ es deficiente,
se añade $aw$. Sus extremos son distintos y no adyacentes, y todo ciclo
nuevo tiene longitud al menos $\operatorname{dist}_J(a,w)+1\ge g$.
Se permite que $w=b$.

En otro caso, $w$ tiene una única pareja $y$ en $R$. Se sustituye


$$
wy\quad\text{por}\quad aw,\ by.
\tag{4.3}
$$


Los cuatro extremos son distintos: $a,b$ no están cubiertos, mientras
$w,y$ sí. Las dos aristas añadidas son nuevas, pues sus distancias
anteriores son al menos $g-1\ge3$. Se preserva el invariante del
emparejamiento.

Un ciclo nuevo que use exactamente una arista añadida tiene longitud
al menos $g$. Si usa ambas, eliminarlas deja dos caminos antiguos
en $J-wy$. Hay dos formas posibles de emparejar sus extremos.

Si unen $a$ con $b$ y $w$ con $y$, sus longitudes son al menos
$1$ y $g-1$, respectivamente: el segundo camino junto con $wy$
formaría un ciclo en $J$. El nuevo ciclo tiene longitud al menos $g+2$.

Si unen $a$ con $y$ y $b$ con $w$, la arista antigua $wy$
y las dos condiciones de distancia implican


$$
\operatorname{dist}_J(a,y)\ge g-2,\qquad
\operatorname{dist}_J(b,w)\ge g-2.
$$


El ciclo nuevo tiene entonces longitud al menos $2(g-2)+2=2g-2\ge g$.
Así, todos los casos preservan la cota de cintura.
 $\square$

![Figura 3](figures-md/augmentation-es.svg)

*Figura 3. Esquema del intercambio de (4.3). Los vértices deficientes $a,b$ pasan a estar cubiertos. La arista removible $wy$ se sustituye por $aw,by$; las aristas protegidas permanecen. Las condiciones bajo los paneles se refieren a distancias en el grafo antiguo $J$. La demostración trata también ciclos que contienen ambas aristas nuevas.*

### 4.4. Terminación y cara expuesta

**Demostración del Teorema 4.1.** 
El número de vértices de grado dos en cualquier grafo de grados dos o tres
y orden par es par, por la suma de grados. Siempre que quede un déficit,
hay dos vértices deficientes distintos. Se aplican los
Lemas 4.2 y 4.3.

Si el núcleo tiene $d$ vértices de grado dos, el número inicial de
déficits en $B$ es


$$
(d-2)+(2^g-2)=d+2^g-4.
$$


Cada aumento reduce ese número exactamente en dos. La construcción
termina, por tanto, después de exactamente


$$
\frac{d+2^g-4}{2}
\tag{4.4}
$$


operaciones. El conjunto de vértices no cambia. El grafo final es cúbico,
simple y tiene cintura al menos $g$. Contiene al grafo generador
protegido 2-conexo $B$, por lo que es 2-conexo.

El emparejamiento exterior alternado $P_0$ está protegido. Cada
emparejamiento perfecto $m$ del núcleo se extiende a $m\cup P_0$.
Para la afirmación sobre caras, supóngase que existe un emparejamiento así y sea


$$
E_{\mathrm{keep}}=E(G)\cup P_0,\qquad N=N_0+2^g.
$$


Todo emparejamiento $M$ de $H$ satisface


$$
\chi^M(E_{\mathrm{keep}})\le |M|\le N/2.
$$


Hay igualdad exactamente para los emparejamientos perfectos que usan
solo $E_{\mathrm{keep}}$. Cada vértice exterior debe entonces usar su
única arista disponible de $P_0$, y las aristas del núcleo forman un
emparejamiento perfecto de $G$. Por consiguiente,


$$
P_M(H)\cap\{x:x(E_{\mathrm{keep}})=N/2\}
=\operatorname{conv}\{\chi^{m\cup P_0}:m\text{ perfecto en }G\}.
\tag{4.5}
$$


La misma igualdad vale con $P_{\mathrm{PM}}(H)$ en lugar de $P_M(H)$.
Ambas son caras expuestas. La proyección sobre $E(G)$ y la extensión
por coordenadas exteriores fijas son aplicaciones afines inversas.
La cara de $P_M(H)$ es propia, pues el emparejamiento vacío tiene valor cero.
 $\square$

**Corolario 4.4 (Grafo anfitrión selector completado).** 
Para todo $n\ge4$ par y $g\ge4$ entero, existe un grafo simple cúbico
y 2-conexo $H_{n,g}$ de orden


$$
N=N_0(g)+2^g
\tag{4.6}
$$


y cintura al menos $g$. Existe una cara expuesta de $P_M(H_{n,g})$
afínmente isomorfa a $P_{\mathrm{PM}}(K_n)$. Todo emparejamiento perfecto base $m$
tiene un emparejamiento perfecto incluido distinguido $\widehat m$,
formado por su extensión única al núcleo y el emparejamiento exterior
fijo $P_0$.

**Demostración.** 
Se aplica el Teorema 4.1 al núcleo del
Lema 3.1 con el espaciado (3.4) y se compone
su isomorfismo de caras con el Corolario 3.2.
 $\square$

## 5. Transferencia robusta mediante tests afines

Esta sección separa dos cuestiones. Primero, un levantamiento PSD convierte
tests afines válidos en un conjunto finito de puntos en una factorización
PSD. Segundo, el grafo completado proporciona tests que siguen siendo
válidos bajo aproximación y evalúan a la matriz desplazada.

Los desplazamientos positivos de holguras de emparejamientos ya aparecen
en las cotas inferiores de aproximación por programación lineal de
Braun y Pokutta [3, Sección 2.2.3]. Su matriz coincide
con la matriz desplazada usada aquí, salvo transposición y un factor
escalar positivo. El argumento presente usa factores PSD y verifica
cada test seleccionado sobre todo el conjunto aproximante, con el
presupuesto exacto que se demuestra más adelante.

### 5.1. Un lema de factorización finita

**Lema 5.1 (Evaluaciones PSD).** 
Sean $B_1,\ldots,B_s\in\mathbb S_+^r$. Un vector $y\in\mathbb R^s$ tiene la forma


$$
y_j=\operatorname{tr}(AB_j)\quad(1\le j\le s)
\qquad\text{para algún }A\in\mathbb S_+^r
$$


si y solo si, para todo $c\in\mathbb R^s$,


$$
\sum_jc_jB_j\succeq0
\quad\Longrightarrow\quad
\sum_jc_jy_j\ge0.
\tag{5.1}
$$



**Demostración.** 
La necesidad se deduce de la autodualidad del cono PSD. Para la suficiencia,
considérese el cono convexo


$$
\mathcal E=\{(\operatorname{tr}(AB_j))_{j=1}^s:A\succeq0\}.
$$


Este cono particular de evaluaciones es cerrado. Sean $S=\sum_jB_j$
y $U=\operatorname{im}S$. Como todos los $B_j$ son PSD, cada uno
se anula sobre $\ker S$. Comprimir $A$ a $U$ preserva, por tanto,
la positividad y todas las evaluaciones. Si $U=\{0\}$, entonces
$\mathcal E=\{0\}$. En otro caso $S$ es definida positiva sobre $U$.
Si converge una sucesión de vectores de evaluación, las sumas de sus
coordenadas están acotadas. Para los testigos comprimidos $A_\ell\succeq0$,


$$
\lambda_{\min}(S|_U)\operatorname{tr}(A_\ell)
\le \operatorname{tr}(A_\ell S)=\sum_j\operatorname{tr}(A_\ell B_j).
$$


Sus trazas y, por tanto, sus normas están acotadas. Una subsucesión
converge a un testigo PSD del vector de evaluación límite.

Si $y\notin\mathcal E$, separar el cono convexo cerrado da un vector $c$ con


$$
\sum_jc_jy_j<0,\qquad
\operatorname{tr}\!\left(A\sum_jc_jB_j\right)\ge0
\quad\text{para todo }A\succeq0.
$$


La autodualidad implica $\sum_jc_jB_j\succeq0$, en contradicción con
(5.1).
 $\square$

La positividad de las matrices $B_j$ es esencial para este argumento
de cerradura. No se afirma que una imagen lineal arbitraria de un
cono PSD sea cerrada.

**Lema 5.2 (Tests afines finitos).** 
Supóngase que $K$ tiene un levantamiento PSD afín de orden $q$.
Sean $v_1,\ldots,v_s\in K$, con $s\ge1$, y sean
$\ell_1,\ldots,\ell_h$ funciones afines no negativas sobre $K$.
Entonces


$$
\operatorname{rank}_{\mathrm{psd}}\bigl((\ell_i(v_j))_{i,j}\bigr)\le q+1.
\tag{5.2}
$$


No se necesita ninguna hipótesis de factibilidad estricta, cerradura
ni existencia de filas ajustadas.

**Demostración.** 
Escríbase $K=\pi(\mathcal L\cap\mathbb S_+^q)$ y elíjanse
$X_j\in\mathcal L\cap\mathbb S_+^q$ con $\pi(X_j)=v_j$.
Se usan los factores de columna comunes


$$
B_j=\operatorname{diag}(X_j,1)\in\mathbb S_+^{q+1}.
$$


Fíjese una fila y sean $f=\ell_i\circ\pi$, $y_j=f(X_j)$.
Por el Lema 5.1, basta verificar
(5.1).

Si $\sum_jc_jB_j\succeq0$, entonces


$$
Q:=\sum_jc_jX_j\succeq0,\qquad s_0:=\sum_jc_j\ge0.
$$


Cuando $s_0>0$, los coeficientes $c_j/s_0$ suman uno, así que
$Q/s_0\in\mathcal L\cap\mathbb S_+^q$. Por afinidad,


$$
0\le f(Q/s_0)=\frac1{s_0}\sum_jc_jf(X_j).
$$


Cuando $s_0=0$, fíjese un índice $j_0$. Para todo $u\ge0$,


$$
X_{j_0}+uQ\in\mathcal L\cap\mathbb S_+^q.
$$


En efecto, los coeficientes de su expresión en los $X_j$ suman uno
y es una suma de matrices PSD. Por tanto,


$$
0\le f(X_{j_0}+uQ)
=f(X_{j_0})+u\sum_jc_jf(X_j).
$$


La pendiente debe ser no negativa. El Lema 5.1 proporciona
el factor de fila $A_i\succeq0$. Los $B_j$ comunes, junto con los
factores de fila, demuestran (5.2).
 $\square$

### 5.2. Filas complementarias

Para $n$ par, un conjunto impar $S\subseteq V(K_n)$ tiene complemento
impar y su corte no cambia al complementarlo. De ahí


$$
A_n(\rho)_{S,m}=A_n(\rho)_{S^c,m}.
\tag{5.3}
$$


Sea $A_n^{\mathrm{sm}}(\rho)$ la matriz que retiene solo las filas con
$|S|\le n/2$.

**Lema 5.3 (Bastan las filas pequeñas).** 
Para todo $n$ par, $0<\rho<1$ y orden de factores $r$, la matriz
$A_n(\rho)$ tiene una factorización PSD de orden $r$ si y solo si
$A_n^{\mathrm{sm}}(\rho)$ la tiene. En particular, sus rangos PSD coinciden.

**Demostración.** 
Restringir una factorización prueba una dirección. Para la otra,
toda fila omitida es igual a la fila retenida de su complemento,
por (5.3). Se reutiliza ese factor de fila para extender
la factorización.
 $\square$

La mayor cardinalidad impar retenida es


$$
s_*=\frac n2-\mathbf 1_{\{4\mid n\}}.
\tag{5.4}
$$


Para longitud de selector $L=L(g)$, sea


$$
D=Ls_*-1\le N_0/2-1.
\tag{5.5}
$$



### 5.3. Evaluaciones exactas en el grafo completado

Fíjese $H=H_{n,g}$ del Corolario 4.4. Para cada conjunto
impar retenido $S$, sea $U_S$ la unión de sus caminos selectores completos.
No contiene vértices exteriores y tiene cardinalidad impar $|U_S|=L|S|$.
Se define


$$
f_S(x)=|U_S|-1+\rho-2x(E_H[U_S]).
\tag{5.6}
$$


El conjunto de aristas de esta expresión corresponde al grafo completado.
Incluye las eventuales aristas nuevas entre vértices del núcleo en $U_S$.

**Proposición 5.4 (Transferencia desplazada robusta).** 
Sean $0<\rho<1$ y $\varepsilon\ge0$. Si


$$
P_M(H)\subseteq K\subseteq(1+\varepsilon)P_M(H),
\qquad \varepsilon D\le\rho,
$$


entonces


$$
\boxed{\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge\operatorname{rank}_{\mathrm{psd}} A_n(\rho)-1.}
\tag{5.7}
$$



**Demostración.** 
Para $x\in K$, la desigualdad de conjunto impar (2.4)
y la inclusión exterior dan


$$
2x(E_H[U_S])\le(1+\varepsilon)(|U_S|-1).
$$


En consecuencia,


$$
f_S(x)\ge \rho-\varepsilon(|U_S|-1)\ge\rho-\varepsilon D\ge0.
\tag{5.8}
$$



Sea $\widehat m$ el emparejamiento perfecto incluido distinguido
asociado al emparejamiento perfecto base $m$. No usa enlaces ni aristas
adicionales de completación. Como $U_S$ es una unión de selectores completos,


$$
|\widehat m\cap\delta_H(U_S)|
=|m\cap\delta_{K_n}(S)|.
$$


Usar (2.3) en (5.6) da la identidad exacta


$$
f_S(\chi^{\widehat m})
=|m\cap\delta_{K_n}(S)|-1+\rho
=A_n(\rho)_{S,m}.
\tag{5.9}
$$


El desplazamiento es el mismo en cada fila. El error de aproximación
interviene solo en la estimación de validez (5.8).

Si $K$ tiene un levantamiento de orden $q$, el
Lema 5.2 aplicado a estos tests y columnas da


$$
\operatorname{rank}_{\mathrm{psd}} A_n^{\mathrm{sm}}(\rho)\le q+1.
$$


El Lema 5.3 prueba (5.7). Si $K$ no
tiene levantamiento finito, la conclusión vale por definición.
 $\square$

El argumento vale en todo $K$. No supone que el conjunto aproximante
preserve la cara expuesta construida en el Teorema 4.1.

**Proposición 5.5 (Presupuesto exacto para estos tests).** 
Sean $\varepsilon\ge0$ y $0<\rho<1$. Para los tests afines retenidos
(5.6), todos son no negativos en el conjunto exterior completo
$(1+\varepsilon)P_M(H)$ si y solo si


$$
\varepsilon(Ls_*-1)\le\rho.
\tag{5.10}
$$


Con $\rho=1/2$, basta elegir $\varepsilon=1/N_0$.

**Demostración.** 
La suficiencia es (5.8). Para la necesidad, elíjase $S$
de tamaño impar $s_*$. Existe un emparejamiento perfecto base que cruza
su corte exactamente una vez: se empareja un vértice de $S$ con uno de
$S^c$, y se empareja el número par restante de vértices dentro de cada lado.
Para su extensión,


$$
2\chi^{\widehat m}(E_H[U_S])=Ls_*-1=D.
$$


Evaluar el test correspondiente en el punto dilatado da


$$
f_S\bigl((1+\varepsilon)\chi^{\widehat m}\bigr)=\rho-\varepsilon D.
$$


La no negatividad fuerza (5.10). Finalmente,


$$
\frac{D}{N_0}\le\frac12-\frac1{N_0}<\frac12.
$$


 $\square$

Esta afirmación de necesidad se refiere a los tests especificados sobre
todo el conjunto exterior. No excluye otra familia de tests válidos ni
otro argumento de transferencia.

**Corolario 5.6 (Una cota exponencial al nivel del anfitrión).** 
Para $n$ par suficientemente grande, cada entero $g\ge4$, cada
$\varepsilon\ge0$ y cada conjunto $K$ que satisface


$$
P_M(H_{n,g})\subseteq K\subseteq(1+\varepsilon)P_M(H_{n,g}),
\qquad \varepsilon N_0(g)\le1,
$$


cumplen


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{\beta n}-1,
$$


donde $\beta>0$ es la constante fuente del Teorema 2.1.

**Demostración.** 
El presupuesto implica $\varepsilon D\le1/2$. Se aplica la
Proposición 5.4 con $\rho=1/2$, seguida del
Teorema 2.1.
 $\square$

## 6. Equilibrio de los parámetros

La construcción tiene dos costos: el núcleo selector tiene orden
$N_0(g)=\Theta(n^2g)$ y el ciclo exterior tiene orden $2^g$.
La cota inferior fuente es exponencial en $n$. Esta sección elige $g$
para que el presupuesto de aproximación permita el mayor tamaño fuente
con la cintura logarítmica requerida.

### 6.1. Una familia para cada precisión prescrita

Fijemos $a>0$ y sea


$$
b=\min\{a,1\}.
$$


Para cada $n\ge4$ par, sea $g=g(n,b)$ el menor entero $g\ge4$ para el cual


$$
2^{bg}\ge N_0(g).
\tag{6.1}
$$


Tal entero existe: con $n$ fijo, el Lema 3.3
acota $N_0(g)$ por una función lineal de $g$, mientras $2^{bg}$
crece exponencialmente.

**Lema 6.1 (Tamaño equilibrado).** 
Para esta elección de $g$, sean $X=2^g$ y $N=N_0(g)+X$.
Entonces


$$
N_0(g)\le X^b<2N_0(g),
\qquad
X<N\le2X.
\tag{6.2}
$$


Además,


$$
g\ge\log_2N-1,
\qquad
N^{-a}N_0(g)\le1.
\tag{6.3}
$$


Cuando $n$ tiende a infinito a través de enteros pares,


$$
n=\Theta_b\!\left(\frac{N^{b/2}}{\sqrt{\log N}}\right).
\tag{6.4}
$$


Una dirección explícita de esta estimación es


$$
n\ge
\sqrt{\frac{\log 2}{2}}\,
\frac{N^{b/2}}{\sqrt{\log N}}.
\tag{6.5}
$$



**Demostración.** 
Para $g=4$, el núcleo tiene orden $n(2n-3)\ge20$, mientras
$2^{4b}\le16$. Así, el $g$ mínimo es mayor que cuatro.
La minimalidad y la monotonía del orden del núcleo dan


$$
N_0(g)\le2^{bg}
<2^bN_0(g-1)\le2N_0(g).
$$


Como $b\le1$, también $N_0(g)\le X^b\le X$.
Se siguen las cotas de orden en (6.2).
En particular, $N\le2^{g+1}$, que prueba la desigualdad de escala de cintura.
Como $a\ge b$ y $N\ge X\ge1$,


$$
N^a\ge X^a\ge X^b\ge N_0(g).
$$


Este es el presupuesto de aproximación requerido.

El primer par de cotas implica


$$
N^b=\Theta_b(N_0(g))=\Theta_b(n^2g).
$$


El segundo par da $g=\log_2N+O(1)$. Ambas estimaciones prueban
(6.4). Para la cota inferior explícita, usamos
$2^b\le2$ y el Lema 3.3:


$$
N^b\le2^bX^b<4N_0(g)\le2n^2g
<\frac{2}{\log 2}\,n^2\log N.
$$


Reordenar demuestra (6.5).
 $\square$

**Demostración de los Teoremas 1.2 y 1.1.** 
Para cada $n$ par suficientemente grande, se elige el anfitrión
$H_{n,g(n,b)}$ del Corolario 4.4. Es simple, cúbico y
2-conexo. Su cintura es al menos $g\ge\log_2N-1$, por el
Lema 6.1. Su orden tiende a infinito porque
$N\ge N_0(g)\ge n$.

Sea $\varepsilon=N^{-a}$. El presupuesto de (6.3)
permite aplicar el Corolario 5.6 a todo
conjunto entre las inclusiones prescritas. Con $\beta>0$ del
Teorema 2.1,


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{\beta n}-1.
$$


Para $n$ suficientemente grande, el lado derecho es al menos
$2^{\beta n/2}$. La ecuación (6.5) da


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge
2^{\,c\,N^{b/2}/\sqrt{\log N}},
\qquad
c=\frac{\beta}{2}\sqrt{\frac{\log 2}{2}}>0.
\tag{6.6}
$$


Esto prueba el Teorema 1.2. La constante se puede elegir
independientemente de $a$; la familia se elige usando $b$.
Para todo $a\ge1$, $b=1$, por lo que se usa la misma familia.
Equivalentemente, su garantía a error $1/N$ se aplica a todo
error menor $N^{-a}$.
Por último, fijar $a=1$ en (6.6) da
$N^{1/2}/\sqrt{\log N}=\sqrt{N/\log N}$, lo que prueba el
Teorema 1.1.
 $\square$

El equilibrio también determina con más precisión la cintura objetivo.

**Proposición 6.2 (Escala crítica).** 
Para $0<b\le1$ fijo, la elección mínima en (6.1)
satisface


$$
g=\frac{2}{b}\log_2 n+
  \frac{1}{b}\log_2\log_2 n+O_b(1).
\tag{6.7}
$$


El orden completado satisface


$$
N=\Theta_b\!\bigl(n^{2/b}(\log n)^{1/b}\bigr).
\tag{6.8}
$$



**Demostración.** 
Por (6.2) y el Lema 3.3,
$2^{bg}=\Theta(n^2g)$. Tomar logaritmos de base dos da


$$
bg=2\log_2n+\log_2g+O(1).
\tag{6.9}
$$


Esto implica primero $g=\Omega_b(\log n)$, pues $g\ge4$.
Para una cota superior, se usa
$\log_2g\le (b/2)g+C_b$, donde $C_b$ depende solo de $b$.
Sustituir en (6.9) da $g=O_b(\log n)$.
Por tanto,


$$
\log_2g=\log_2\log_2n+O_b(1).
$$


Sustituir nuevamente en (6.9) prueba
(6.7). Exponenciar esta estimación y usar
$2^g<N\le2^{g+1}$ demuestra (6.8).
 $\square$

### 6.2. Cintura objetivo fija

**Corolario 6.3 (Cintura objetivo fija).** 
Para todo entero $g\ge4$, existen una constante $c_g>0$ y grafos
simples finitos, cúbicos y 2-conexos $H$ arbitrariamente grandes,
de orden $N$ y cintura al menos $g$, tales que


$$
P_M(H)\subseteq K\subseteq(1+N^{-1})P_M(H)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{c_g\sqrt N}.
$$



**Demostración.** 
Se mantiene $g$ fijo y se hace tender a infinito el orden fuente par $n$.
El selector y la completación aditiva dan


$$
N=N_0(n,g)+2^g,
\qquad N_0(n,g)\le n^2g/2,
\qquad N\le(g+2^g)n^2.
$$


Para $\varepsilon=1/N$, el presupuesto $\varepsilon N_0\le1$ es automático.
El Corolario 5.6 da
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{\beta n}-1$, que es
al menos $2^{\beta n/2}$ para $n$ suficientemente grande. Basta tomar


$$
c_g=\frac{\beta}{2\sqrt{g+2^g}}>0.
$$


Los órdenes de los anfitriones no están acotados, pues $N\ge n$.
 $\square$

El corolario aísla el costo de exigir cintura logarítmica en esta
construcción. Para $g$ fijo, el orden del selector es $\Theta_g(n^2)$;
elegir $g=\Theta(\log N)$ introduce el factor $\sqrt{\log N}$
en el denominador de la cota del tamaño fuente. Tomar $g=4$ ya hace
que los anfitriones sean libres de triángulos, como requiere la identidad
del Artículo II.

### 6.3. Una familia para todas las precisiones fijas

Un ciclo exterior mayor permite fijar la familia antes de elegir
el exponente de precisión. Para $k\ge0$, se toma


$$
h=k+4,\qquad n_k=2^h,\qquad g_k=h^2,
\tag{6.10}
$$


y $J_k=H_{n_k,g_k}$. Escribimos


$$
C_k=N_0(g_k),\qquad V_k=C_k+2^{h^2}.
$$


Aquí $C_k$ se evalúa con tamaño fuente $n_k$.
Estas elecciones no dependen de $a$.

**Lema 6.4 (Estimaciones de la familia común).** 
Para cada $k\ge0$,


$$
2^{h^2}<V_k\le2^{h^2+1},
\qquad
g_k\ge\log_2V_k-1.
\tag{6.11}
$$


Cuando $k$ tiende a infinito,


$$
\frac{C_k}{2^{h^2}}\longrightarrow0,
\qquad
\log_2V_k-h^2\longrightarrow0.
\tag{6.12}
$$


Para todo $a>0$ fijo,


$$
V_k^{-a}C_k\longrightarrow0.
\tag{6.13}
$$



**Demostración.** 
El Lema 3.3 da


$$
\frac{1}{9}\,2^{2h}h^2\le C_k
\le\frac{1}{2}\,2^{2h}h^2.
$$


Para enteros $h\ge4$, la desigualdad elemental $h^2/2\le2^h$ da


$$
C_k\le2^{3h}\le2^{h^2}.
$$


Esto prueba (6.11). Para los límites, la cota más
fina del núcleo da


$$
0\le\frac{C_k}{2^{h^2}}
\le\frac{h^2}{2}\,2^{2h-h^2}\longrightarrow0.
$$


El resto logarítmico es


$$
\log_2V_k-h^2
=\log_2\!\left(1+\frac{C_k}{2^{h^2}}\right),
$$


que tiende a cero por continuidad. Finalmente, $V_k\ge2^{h^2}$
implica, para $a>0$ fijo,


$$
0\le V_k^{-a}C_k
\le\frac{h^2}{2}\,2^{2h-ah^2}\longrightarrow0.
$$


El término cuadrático negativo domina los términos lineales y logarítmicos
del exponente.
 $\square$

**Demostración del Teorema 1.3.** 
Los anfitriones $J_k$ son simples, cúbicos y 2-conexos. Sus órdenes
tienden a infinito y (6.11) da la cota de cintura.
Se fija $a>0$ solo después de elegir esta familia.
La ecuación (6.13) da $V_k^{-a}C_k\le1$
para $k$ suficientemente grande. Como $n_k$ también tiende a infinito,
el Corolario 5.6 da


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge2^{\beta 2^h}-1
\ge2^{(\beta/2)2^h}
$$


para $k$ suficientemente grande. Por otra parte, (6.11) implica


$$
2^{\sqrt{\log_2V_k}}
\le2^{\sqrt{h^2+1}}\le2^{h+1}.
$$


Por tanto,


$$
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)
\ge2^{\,c_0\,2^{\sqrt{\log_2V_k}}},
\qquad c_0=\beta/4>0.
$$


La constante $c_0$ es independiente de $a$. Solo el umbral
para $k$ depende del exponente de precisión.
 $\square$

**Corolario 6.5 (Complejidad superpolinomial).** 
Para todo $a>0$ y $d>0$ fijos, todos los miembros suficientemente
grandes de la familia común satisfacen


$$
P_M(J_k)\subseteq K\subseteq(1+V_k^{-a})P_M(J_k)
\quad\Longrightarrow\quad
\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge V_k^d.
$$



**Demostración.** 
Sea $u=\sqrt{\log_2V_k}$, que tiende a infinito.
La comparación deseada de logaritmos es $c_0 2^u\ge d u^2$.
Vale para $k$ suficientemente grande porque $2^u/u^2$ tiende a infinito.
Se aplica el Teorema 1.3.
 $\square$

### 6.4. Una familia común más rápida

**Demostración del Teorema 1.4.** 
Para $h=k+8$, se elige orden fuente $n_h=2^h$, cintura objetivo
$g_h=h\lceil\log_2h\rceil$ y anfitrión completado $F_k$ antes de
fijar el exponente de precisión. Escribimos $W_k=C_h+2^{g_h}$, donde
$C_h=N_0(n_h,g_h)$. Como $g_h\le h^2\le2^h$ para $h\ge8$,
la estimación del núcleo da


$$
C_h\le 2^{3h}.
$$


También $g_h\ge3h$, así que


$$
2^{g_h}<W_k\le2^{g_h+1}.
$$


Esto da la cintura logarítmica requerida y $W_k\to\infty$.
Para cada $a>0$ fijo y todo $h$ suficientemente grande,
$a\lceil\log_2h\rceil\ge3$, y entonces


$$
W_k^{-a}C_h\le2^{3h-ag_h}\le1.
$$


Por ello el Corolario 5.6 da
$\operatorname{xc}_{\mathrm{psd}}^{\mathrm{aff}}(K)\ge2^{c2^h}$ para $h$ suficientemente grande,
con un $c>0$ fijo.

Resta expresar el exponente en términos del orden del anfitrión.
Sea $M=\log_2W_k$. Para $h\ge8$,


$$
h\le g_h\le M\le h(\log_2h+1)+1
\le\tfrac32h\log_2h.
$$


Como $\log_2M\ge\log_2h>0$,


$$
\frac{M}{2\log_2M}\le\frac34h,
\qquad
W_k^{1/(2\log_2\log_2W_k)}\le2^{3h/4}.
$$


Finalmente, $2^{3h/4}\le c2^h$ para $h$ suficientemente grande;
por ejemplo, basta $h\ge4\log_2(1/c)$.
Sustituir en la cota de transferencia prueba la tasa enunciada.
La sucesión de anfitriones se eligió antes de $a$; solo su umbral
depende de $a$.
 $\square$

### 6.5. El límite de la elección de parámetros actual

La pérdida logarítmica tiene una interpretación precisa para esta
construcción. El enunciado siguiente se refiere al tamaño fuente
accesible mediante los selectores y tests afines especificados.

**Proposición 6.6 (Un techo para los parámetros actuales).** 
Sean $a>0$, $b=\min\{a,1\}$ y $H_{n,g}$ un anfitrión selector
completado con $n\ge4$ par, $g\ge4$ y orden $N$.
Supóngase que


$$
g\ge\log_2N-1
$$


y todos los tests (5.6) con $\rho=1/2$ son no negativos
sobre $(1+N^{-a})P_M(H_{n,g})$. Entonces


$$
N_0(g)\le\frac52N^b,
\qquad
n\le\sqrt{45\log 2}\,
       \frac{N^{b/2}}{\sqrt{\log N}}.
\tag{6.14}
$$



**Demostración.** 
La cardinalidad impar retenida máxima satisface $s_*\ge n/4$.
También $L\ge5$ y $s_*\ge1$, así que $Ls_*\ge5$.
En consecuencia,


$$
N_0=nL\le4Ls_*\le5(Ls_*-1)=5D.
$$


Por la Proposición 5.5, la validez de los tests
fuerza $N^{-a}D\le1/2$. Así, $N_0\le(5/2)N^a$.
Combinar con $N_0\le N$ prueba la primera desigualdad de
(6.14).

La cota inferior del núcleo da


$$
n^2g\le9N_0\le\frac{45}{2}N^b.
$$


Aquí $N\ge2^g\ge16$. Por tanto, la escala logarítmica supuesta implica


$$
g\ge\log_2N-1\ge\frac{\log N}{2\log 2}.
$$


Combinar las dos últimas expresiones y tomar raíces cuadradas prueba
la segunda desigualdad.
 $\square$

Juntas, (6.4) y (6.14) muestran que
la elección equilibrada alcanza la escala de tamaño fuente disponible
salvo factores constantes. Esta es una restricción del argumento de
selectores y tests actual. No es una cota superior de complejidad de
extensión PSD, ni excluye una cota inferior más fuerte obtenida con
otros selectores u otros tests válidos.

## 7. Imágenes PSD potenciadas y una relajación más gruesa

### 7.1. Coordenadas intrínsecas de arista

Para un grafo $H$ y un exponente real $r\ge2$, se define la imagen
PSD dispersa potenciada directamente en sus coordenadas de arista:


$$
\mathcal Q_r(H)=
\left\{
\bigl(|Y_{uv}|^r\bigr)_{uv\in E(H)}:
\begin{array}{l}
Y\in\mathbb S^{V(H)},\quad I+Y\succeq0,\\
Y_{uu}=0\quad(u\in V(H)),\\
Y_{uv}=0\quad(u\ne v,\ uv\notin E(H))
\end{array}
\right\}.
\tag{7.1}
$$


Las coordenadas indexadas por no aristas están ausentes del espacio
ambiente. Para $H$ libre de triángulos, la identidad con el politopo
de emparejamientos del Artículo II [13] da


$$
\operatorname{conv}\mathcal Q_r(H)=P_M(H)\qquad(r\ge2).
\tag{7.2}
$$



**Corolario 7.1 (Imágenes PSD potenciadas).** 
Para todo $r\ge2$, los Teoremas 1.1,
1.2, 1.3 y 1.4,
y el Corolario 6.3, siguen siendo válidos si sus
inclusiones se escriben como


$$
\operatorname{conv}\mathcal Q_r(H)\subseteq K
\subseteq(1+\varepsilon)\operatorname{conv}\mathcal Q_r(H),
$$


con los mismos anfitriones, errores y cotas inferiores. El espacio
ambiente es $\mathbb R^{E(H)}$, y se mide el orden del levantamiento
del mismo modo que antes.

**Demostración.** 
Todos los anfitriones tienen cintura al menos cuatro, por lo que
son libres de triángulos. Se sustituye (7.2)
en el teorema correspondiente. La identidad ya está expresada en el
espacio intrínseco de aristas, así que la sustitución no requiere
coordenadas adicionales ni otra dimensión de levantamiento.
 $\square$

La aplicación $Y\mapsto(|Y_{uv}|^r)_{uv\in E(H)}$ de
(7.1) es no lineal. Las conclusiones conciernen a los
órdenes de levantamientos PSD afines de conjuntos convexos que aproximan
su envolvente convexa.

### 7.2. La relajación de grado

Los mismos grafos admiten una descripción lineal pequeña a una precisión
más gruesa. Para un grafo $H$, sea


$$
D(H)=\{x\in\mathbb R^{E(H)}:
x_e\ge0\ (e\in E(H)),\
x(\delta_H(v))\le1\ (v\in V(H))\}.
\tag{7.3}
$$



**Proposición 7.2 (Una relajación de grado a escala de cintura).** 
Si $H$ es un grafo simple finito de cintura al menos un entero $g\ge2$,
entonces


$$
\boxed{P_M(H)\subseteq D(H)
\subseteq\left(1+\frac{1}{g-1}\right)P_M(H).}
\tag{7.4}
$$


La descripción (7.3) usa $|E(H)|+|V(H)|$
desigualdades. Para un grafo cúbico de $N$ vértices, ese número es
$5N/2$.

**Demostración.** 
Todo vector de emparejamiento satisface las desigualdades de no
negatividad y grado, lo que prueba la primera inclusión.
Para la segunda, sea $x\in D(H)$ y $y=((g-1)/g)x$.
El teorema del politopo de emparejamientos de Edmonds [5]
afirma que las desigualdades de grado, no negatividad y conjunto impar


$$
z(E_H[U])\le\frac{|U|-1}{2}
\qquad(|U|\text{ impar})
$$


describen $P_M(H)$. La no negatividad y las desigualdades de grado
valen para $y$. Fijemos un conjunto impar $U$.

Si $|U|<g$, el grafo inducido $H[U]$ no tiene ciclos. Es un bosque,
por lo que tiene una bipartición $U=A\mathbin{\dot\cup}B$.
Sumar las desigualdades de grado en cualquiera de las partes da


$$
x(E_H[U])\le\min\{|A|,|B|\}
\le\frac{|U|-1}{2}.
$$


Las aristas que salen de $U$ no invalidan estas estimaciones, pues
sus coordenadas son no negativas. Como $0\le(g-1)/g\le1$, la misma
desigualdad de conjunto impar vale para $y$.

Si $|U|\ge g$, sumar las desigualdades de grado sobre $U$ da


$$
2x(E_H[U])\le |U|.
$$


Por tanto,


$$
2y(E_H[U])
\le\frac{g-1}{g}|U|
\le |U|-1.
$$


Se verifican así todas las desigualdades de conjunto impar. El teorema
de Edmonds da $y\in P_M(H)$, así que $x\in(g/(g-1))P_M(H)$,
como se quería.

Hay una desigualdad de no negatividad por arista y una de grado
por vértice. En un grafo cúbico, la suma de grados da
$2|E(H)|=3N$, luego $|E(H)|+N=5N/2$.
 $\square$

**Corolario 7.3 (Dos escalas de precisión en los mismos anfitriones).** 
Cada familia de anfitriones de los Teoremas 1.2,
1.3 y 1.4 tiene una relajación de grado
con $5N/2$ desigualdades lineales explícitas y error relativo
$O(1/\log N)$. Sobre los mismos anfitriones, toda aproximación
a la precisión inversamente polinomial fija correspondiente satisface
la cota PSD inferior de ese teorema.
Ambos enunciados se aplican también a las envolventes convexas de
(7.2).

**Demostración.** 
Para un anfitrión de cintura objetivo $g\ge\log_2N-1$, con $N>4$,


$$
\frac{1}{g-1}\le\frac{1}{\log_2N-2}
=O(1/\log N).
$$


La Proposición 7.2 proporciona la descripción lineal
y el error enunciados. Se aplica el teorema de cota inferior
correspondiente a error $N^{-a}$ y luego el
Corolario 7.1 para las imágenes PSD potenciadas.
 $\square$

Para cada $a>0$ fijo, el error $N^{-a}$ es menor, para $N$ suficientemente grande, que
$1/\log N$. Las dos conclusiones conciernen, por tanto, a escalas
de precisión distintas. No determinan la transición entre ellas.

## 8. Formalización y reproducibilidad

La formalización complementaria verifica los enunciados presentados como
demostrados en este manuscrito. Incluye la construcción de grafos, el
argumento de tests afines finitos, el resultado de rango con desplazamiento
fijo, las estimaciones de parámetros y las consecuencias para imágenes
potenciadas y relajación de grado. El archivo de correspondencia
`02_validation/MANUSCRIPT-COVERAGE.md` registra las declaraciones
Lean que sustentan cada enunciado numerado. Esta correspondencia se revisa
por separado de la compilación: una prueba de un enunciado Lean resulta
útil aquí solo cuando ese enunciado tiene el significado matemático previsto.

### 8.1. Procedencia de fuentes y alcance formal

El teorema fuente escrito y su consecuencia exacta para el grafo completo
se atribuyen a OpenAI [9]. El alcance formal seleccionado
de la fuente establece rango sin desplazamiento y crecimiento de
levantamientos exactos superpolinomiales [10].
El complemento local demuestra además el enunciado exponencial para
desplazamiento $1/2$; no trata el teorema fuente para cada desplazamiento
positivo fijo.

El Apéndice A describe la prueba local. Sus pasos
críticos construyen la incidencia expansora finita, la realización efectiva
de emparejamientos y cortes, el funcional positivo sobre cuadrados de grado
bajo y la aproximación uniforme a partir de factores PSD arbitrarios de
orden pequeño. Ninguno de estos objetos o estimaciones se supone como
entrada de investigación externa. El extremo directo para levantamientos
exactos se expone por separado para el Corolario 2.2.

### 8.2. Definiciones y enunciados terminales

La interfaz de grafos usa grafos simples finitos. La cubicidad significa
que cada vértice tiene grado exactamente tres; se comprueba la conectividad
tras eliminar cualquier vértice y el predicado de cintura excluye todos
los ciclos de menor longitud. Los politopos de emparejamientos son envolventes
convexas de vectores de incidencia de emparejamientos efectivos.
Un levantamiento PSD afín es la imagen afín de una sección afín del
cono PSD real, con orden igual a la dimensión matricial.

El teorema fuente también se comprueba según el significado ordinario
de su matriz. Además de la interfaz de rango PSD, el complemento
expone un enunciado terminal que cuantifica directamente sobre
factores reales PSD arbitrarios de fila y columna, cuyas parejas de traza
son


$$
|m\cap\delta(S)|-1+\frac12.
$$


Demuestra que su orden común es exponencial en el orden fuente.
Así, la especialización requerida del Teorema 2.1 se prueba
dentro de la cadena de dependencias formales. No se necesita el teorema
fuente general para otros desplazamientos positivos.

El enunciado terminal central contiene el error literal $1/N$ y
el exponente literal $\sqrt{N/\log N}$. Los otros enunciados terminales
exponen ambos órdenes de cuantificadores de los Teoremas 1.2
y 1.3, además de la familia más rápida del
Teorema 1.4. Equivalencias de coordenadas transfieren
estos resultados al espacio intrínseco de aristas y a las imágenes
PSD dispersas potenciadas. La Tabla 2 identifica
los módulos principales; el archivo de correspondencia completo incluye
los lemas intermedios.

**Tabla 2. Interfaces matemáticas principales del complemento. Los nombres de módulos son relativos al espacio de nombres `PSDHighGirth`.**

| Resultado matemático | Módulo o grupo principal |
| --- | --- |
| Rango exponencial con desplazamiento fijo | `ShiftedRankSource`, `ManuscriptSource` |
| Consecuencia exacta para el grafo completo | `ExactPerfectMatching` |
| Selector y completación aditiva | módulos de construcción `Graph/`, incluido `AdditiveCompletion` |
| Tests afines y presupuesto exacto de error | `AffineLiftTransfer`, `RobustTransfer` |
| Familias de precisión prescrita y común | `MainTheoremA`, `MainTheoremB`, `ManuscriptCentral` |
| Cintura fija y familia común más rápida | `FixedGirth`, `FastCommonFamily`, `FastCommonGrowth` |
| Imágenes potenciadas y relajación LP más gruesa | `PaperTheorems`, `DegreeRelaxation`, `FastCommonConsequences` |

### 8.3. Auditoría del núcleo lógico y fuentes fijadas

El proyecto usa Lean 4.35.0-rc3 y la revisión de Mathlib
`c55e6e78`. El agregado actual contiene 150 módulos del proyecto
y 23 módulos activos de dependencias locales. Una compilación limpia
completó 3.829 trabajos. La auditoría transitiva de axiomas comprobó
3.337 declaraciones, incluidas 2.736 declaraciones de teoremas,
abarcando declaraciones privadas y generadas.
Estos conteos miden el desarrollo comprobado, no resultados matemáticos
independientes. El recibo de ejecución registra comandos, identidad
del compilador y hashes de los registros.

Los únicos axiomas en la clausura de dependencias auditada son


$$
\texttt{propext},\qquad
\texttt{Classical.choice},\qquad
\texttt{Quot.sound}.
$$


La auditoría rechaza declaraciones inseguras y axiomas adicionales,
incluidos marcadores sin demostrar. No se introduce ningún teorema
externo de investigación como axioma. La prueba fuente con desplazamiento
fijo y la conexión con el Artículo II conservan su atribución matemática
aunque los resultados requeridos se prueban dentro del desarrollo comprobado.

Una ejecución independiente en un entorno de GitHub reconstruyó el proyecto
completo desde sus fuentes fijadas, sin reutilizar objetos de compilación
del proyecto. Descargó la caché fijada de Mathlib y reprodujo la compilación
de 3.829 trabajos y la auditoría completa de axiomas; el resultado de la
auditoría coincide byte por byte con el archivado. Esta es una reproducción
en otro entorno de ejecución, no otra implementación del núcleo lógico ni
una rededucción humana de cada prueba. La revisión semántica de
correspondencia sigue siendo distinta de la auditoría del núcleo lógico.

Los registros de integridad identifican el compilador, Mathlib y
las revisiones fuente. También verifican 105 archivos fuente originales
fijados y los distinguen de las adaptaciones locales activas. Se incluyen
el registro de compilación, la auditoría de axiomas, el informe de integridad
de fuentes y los enunciados terminales exactos.

### 8.4. Comprobaciones finitas y algebraicas

El desarrollo utilizó también comprobaciones finitas exactas para ejercitar
la construcción de grafos y las identidades de holgura. El verificador
archivado construye 16 anfitriones y verifica 2.106 pasos de aumento,
incluidos 1.854 intercambios de aristas, junto con 69.744 identidades
exactas de holgura. Comprueba además 117 casos de parámetros.
Una reproducción durante la preparación del manuscrito reprodujo exactamente
el informe archivado. Algunos intercambios crean aristas nuevas entre
vértices del núcleo; las comprobaciones incluyen este comportamiento.

Por separado, se usó Certo Math 0.41.0, commit `2058df1`,
esquema 5, para 28 modelos algebraicos y de optimización auxiliares.
Las 28 reproducciones de certificados sin solver pasaron.
Estos registros respaldan las obligaciones auxiliares especificadas y no
constituyen hipótesis adicionales de las demostraciones Lean.

Estas comprobaciones tienen un papel limitado y explícito. La enumeración
finita comprueba las instancias indicadas y los registros Certo comprueban
las obligaciones algebraicas declaradas. Los enunciados universales de
grafos, argumentos asintóticos y teorema fuente de rango se establecen
mediante las demostraciones y su formalización Lean.

### 8.5. Estructura del paquete

El paquete complementario sigue la estructura de cinco partes de
la serie PSD del autor: manuscrito, validación, reproducibilidad, integridad
y formalización. El manuscrito usa el mismo formato A4 de 11 puntos
con Latin Modern. Sus figuras son diagramas vectoriales generados a partir
de los fuentes TikZ suministrados.

Los scripts de reproducibilidad recompilan el PDF con XeLaTeX y
construyen el proyecto Lean en un espacio separado. El verificador
del paquete comprueba inventario de archivos, hashes y presencia de
etiquetas de enunciados del manuscrito; no reemplaza la auditoría del
núcleo lógico ni la revisión de correspondencia semántica.
El complemento registra las revisiones exactas de las fuentes, las
instrucciones de reproducibilidad y la evidencia de ejecución independiente
de este preprint.

## 9. Preguntas posteriores

La completación aditiva hace que el costo de exigir grado exactamente tres
sea independiente del número de déficits del núcleo. El costo de tamaño
restante de la construcción presente es el orden del selector
$N_0=\Theta(n^2g)$. En cintura logarítmica, este costo produce el factor
$\sqrt{\log N}$ en el denominador del exponente principal.
La Proposición 6.6 explica por qué cambiar solo
el parámetro de equilibrio no elimina ese factor dentro del sistema actual
de selectores y tests. Eliminar la pérdida por esta vía exigiría una
codificación de selectores diferente u otros tests válidos; reequilibrar
los mismos selectores equiespaciados es insuficiente.

La escala de precisión es una segunda pregunta. Los
Teoremas 1.2 y 1.3 establecen dificultad
para todo error inversamente polinomial fijo. La
Proposición 7.2 da una relajación de tamaño lineal a error
$O(1/\log N)$ en los mismos anfitriones. El comportamiento entre
estas escalas sigue abierto. En particular, este artículo no determina
el umbral de aproximación preciso ni demuestra una cota inferior
a error constante.

Finalmente, el Teorema 1.4 mejora la tasa de la
familia común ralentizando el crecimiento del parámetro de cintura.
La elección cuadrática del Teorema 1.3 permanece como
ejemplo más simple. No se afirma que ninguna tasa sea óptima entre
las familias de grafos elegidas antes del exponente de precisión.
Esta pregunta de cuantificadores es distinta de optimizar una familia
para un valor fijo de $a$.

## A. La prueba fuente interna con desplazamiento un medio

El enunciado de desplazamiento fijo es la entrada fuente más fuerte
del artículo. Este apéndice registra la estructura y la contradicción
cuantitativa de su prueba formal local. El enunciado matemático conserva
la atribución a [9]. La prueba local sigue la estrategia
de obstrucción de paridad, realización de emparejamientos y suavizado
de cuadrados de Fourier del manuscrito fuente, especializada al
desplazamiento $1/2$, con construcciones finitas explícitas y estimaciones
comprobadas en Lean. El alcance seleccionado de la fuente se describe
por separado en [10]. El complemento proporciona
los lemas finitos de canales, matrices e incidencias que se usan abajo.
Esta formalización no afirma un resultado para todos los desplazamientos
positivos.

### A.1. Una disposición finita fija

Sea $A_n=A_n(1/2)$. El argumento fija primero constantes independientes
del orden fuente par $n$:


$$
\ell=2^{99},\qquad
\omega=(64\ell^4)^{1000},\qquad
\theta=(\ell\omega^2 2^{\ell-1})^{-1}.
$$


Un resultado demostrado de existencia de canales proporciona un radio
finito $R\ge100$ para este $\theta$ positivo.
Sea $\kappa=4R+100$, y defínanse


$$
T=2\left\lfloor\frac{n}{2\kappa}\right\rfloor,
\qquad u=\frac{n\bmod 2\kappa}{2}.
$$


Hay $T$ celdas y $2u$ vértices restantes, con
$\kappa T+2u=n$. El tamaño $\kappa$ de celda es fijo y finito.
Un umbral suficiente es


$$
n\ge2\kappa\max\{1000,12(\kappa+1)+2\}.
$$


Este garantiza


$$
T\ge1000,\quad T\ge12(\kappa+1)+2,\quad
n+1\le(\kappa+1)(T+2),\quad T\ge\frac{n}{2\kappa}.
$$


La prueba necesita la existencia de este radio finito; no calcula
un valor numérico útil de la constante exponencial.

### A.2. De la holgura de emparejamientos a una función de paridad

Supóngase que $A_n$ tiene factores PSD reales de orden $s\le2^T$.
La normalización por determinante preserva sus parejas y da factores
de fila y columna con


$$
\operatorname{tr} P_S\le n+1,\qquad \operatorname{tr} Q_m\le s.
$$


Este paso no supone simetría ni rango uno.

La prueba construye una incidencia bipartita expansora de grado $100$
sobre las $T$ celdas a partir de $100$ permutaciones. Se retienen por
separado las incidencias, incluidas las paralelas.
Todo subconjunto de celdas $W$ satisface


$$
|\delta(W)|\ge\min\{|W|,T-|W|\}.
$$


Se asignan cargas booleanas de paridad total impar.
Cada celda tiene $99$ bits libres de puerto, y el bit restante queda
determinado por su carga. Una asignación $y\in(\{0,1\}^{99})^T$
tiene un número $d(y)$ de aristas de incidencia inconsistentes.
La paridad total impar implica $d(y)\ge1$.

Canales locales concretos convierten estas asignaciones en cortes
impares efectivos de vértices y emparejamientos perfectos del grafo
completo sobre la disposición. Se emparejan los vértices restantes.
En el soporte del canal, el número de aristas de emparejamiento que
cruzan es exactamente $d(y)$. Por tanto, la pareja de factores promediada
es, para todo parámetro de canal, la misma función


$$
f(y)=d(y)-\tfrac12,\qquad \tfrac12\le f(y)\le n.
$$


Esta identidad exacta conecta la construcción de paridad con la matriz
ordinaria de emparejamientos del Teorema 2.1.

### A.3. Un funcional positivo sobre cuadrados de grado bajo

Sea $D_*=\lfloor T/1000\rfloor$. El grado por bloques de un carácter
de Fourier es el número de celdas de las que depende. La incidencia
expansora y la carga impar determinan un funcional lineal $\Phi$
sobre todas las funciones reales del cubo de asignaciones con


$$
\Phi(1)=1,\qquad
\Phi(h^2)\ge0\ \ (\deg_{\mathrm{block}}h\le D_*),
\qquad \Phi(f)=-\tfrac12,
$$


y


$$
|\Phi(h)|\le\ell^T\|h\|_\infty.
$$


Para un carácter de Fourier, el peso es cero salvo que su patrón de
incidencias sea un corte y su grado por bloques sea a lo sumo $2D_*$.
En otro caso, el peso es el producto de los signos de carga en el
lado pequeño de ese corte. La expansión identifica ese lado en el rango
usado por la construcción.

La matriz de momentos está indexada por patrones de Fourier de grado
por bloques a lo sumo $D_*$. Cada patrón usa a lo sumo $99D_*$
aristas de incidencia. La desigualdad $6\cdot99D_*<T$ da consistencia
entre los tres lados pequeños de corte en un triángulo de la matriz
de momentos. Cada bloque no nulo de clase lateral de cortes es,
en consecuencia, una matriz de Gram de signos de rango uno, que prueba
la positividad sobre los cuadrados requeridos. Cada desacuerdo de
incidencia completado tiene valor funcional cero; por ello
$\Phi(f)=-1/2$.
No hay contradicción con $f\ge1/2$: el funcional es positivo solo
sobre los cuadrados de grado bajo especificados.

### A.4. Suavizado, truncación y contradicción

Los canales locales tienen las marginales uniformes requeridas y
varianza escalar a lo sumo $\theta$. La elección de constantes da


$$
\ell\omega^2 2^{\ell-1}\theta=1.
$$


En particular, se satisface la cota no estricta requerida por el lema
de suavizado. El argumento de suavizado de cuadrados matriciales
selecciona un parámetro de canal y da una representación por cuadrados
de Fourier de los factores suavizados. Emparejar con los factores PSD
de columna y truncar los términos de grado por bloques superior a
$D_*$ produce un número finito de funciones reales $g_i$, cada una
de grado a lo sumo $D_*$, tales que


$$
\left\|f-\sum_i g_i^2\right\|_\infty
\le 2B\delta+B\delta^2,
\qquad B=n+1,\quad\delta=(4\ell)^{-T}.
$$


La estimación usa la cota supuesta $s\le2^T$, las trazas normalizadas
y la realización exacta de emparejamientos. El gran peso de Fourier
$\omega$ controla los términos descartados; una estimación de energía
de la cola y Cauchy–Schwarz dan el error uniforme mostrado.

Aplicar $\Phi$ a ese error da


$$
\left|\Phi\!\left(f-\sum_i g_i^2\right)\right|
\le \ell^T(2B\delta+B\delta^2)
\le3(\kappa+1)(T+2)4^{-T}<\tfrac12.
$$


La última desigualdad se deduce de $T\ge12(\kappa+1)+2$.
Pero $\Phi(f)=-1/2$ y $\Phi(\sum_i g_i^2)\ge0$, una
contradicción. Por ello no hay factorización PSD de orden a lo sumo $2^T$.
Como $T\ge n/(2\kappa)$, esto demuestra una cota exponencial
con la constante absoluta $\beta=1/(2\kappa)>0$.

La revisión de la cadena fuente del complemento registra el mapa
módulo por módulo, los enunciados terminales exactos y los límites de
la revisión semántica:
`02_validation/SOURCE-CHAIN-REVIEW.md`.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas,
Juan Cristóbal, Francisca, Raimundo y Benjamín por su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) asistió en el desarrollo y la comprobación de argumentos,
la formalización en Lean, la preparación del manuscrito y revisiones adicionales
de demostraciones y fuentes. El autor también aportó observaciones de revisión
de Claude y Gemini, examinadas durante la revisión. Se utilizó Python para
comprobaciones finitas exactas de grafos y holguras, y Certo Math 0.41.0 para
obligaciones algebraicas y de optimización auxiliares, con reproducción separada
de sus certificados. Estas comprobaciones se documentan en la
Sección 8; no constituyen hipótesis adicionales de
las demostraciones Lean. El autor conserva la responsabilidad sobre los
argumentos, referencias, código y presentación. Ningún sistema de IA figura
como autor.

## Referencias

1. E. Bampis, A. Giannakos, A. Karzanov, Y. Manoussakis, and I. Milis. *Perfect matching in general vs. cubic graphs: a note on the planar and bipartite cases*. RAIRO — Theoretical Informatics and Applications 34(2), 87–97, 2000. [DOI](https://doi.org/10.1051/ita:2000108).

2. G. Braun, J. Brown-Cohen, A. Huq, S. Pokutta, P. Raghavendra, A. Roy, B. Weitz, and D. Zink. *The matching problem has no small symmetric SDP*. Mathematical Programming 165(2), 643–662, 2017. [DOI](https://doi.org/10.1007/s10107-016-1098-z).

3. G. Braun and S. Pokutta. *The matching problem has no fully polynomial size linear programming relaxation schemes*. IEEE Transactions on Information Theory 61(10), 5754–5764, 2015. [DOI](https://doi.org/10.1109/TIT.2015.2465864).

4. E. D. Demaine, K. Karntikoon, and N. Pitimanaaree. *2-Colorable Perfect Matching is NP-complete in 2-Connected 3-Regular Planar Graphs*. [arXiv:2309.09786v1](https://arxiv.org/abs/2309.09786v1), 2023, §3.3. Theory of Computing Systems 69, article 22, 2025. [DOI](https://doi.org/10.1007/s00224-025-10221-2).

5. J. Edmonds. *Maximum matching and a polyhedron with {0,1}-vertices*. Journal of Research of the National Bureau of Standards, Section B 69B(1–2), 125–130, 1965. [DOI](https://doi.org/10.6028/jres.069B.013).

6. P. Erdős and H. Sachs. *Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl*. Wissenschaftliche Zeitschrift der Martin-Luther-Universität Halle-Wittenberg, Mathematisch-Naturwissenschaftliche Reihe 12(3), 251–258, 1963. [Archive](https://users.renyi.hu/~p_erdos/1963-16.pdf).

7. J. Gouveia, P. A. Parrilo, and R. R. Thomas. *Lifts of convex sets and cone factorizations*. Mathematics of Operations Research 38(2), 248–264, 2013. [DOI](https://doi.org/10.1287/moor.1120.0575).

8. S. Gribling, D. de Laat, and M. Laurent. *Lower bounds on matrix factorization ranks via noncommutative polynomial optimization*. Foundations of Computational Mathematics 19, 1013–1070, 2019. [DOI](https://doi.org/10.1007/s10208-018-09410-y).

9. OpenAI. *Exponential PSD rank of positively shifted matching matrices*. October 5, 2026, Theorem 1.1 and Corollary 1.2. [Pinned preprint](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/shifted-matching-psd.pdf).

10. OpenAI. *Formalization scope for matching polytope PSD rank, family 126*. 2026. [Pinned scope note](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/126.md).

11. OpenAI. *OpenAI Math: repository description and verification status*. 2026. [Repository](https://github.com/openai/math).

12. T. Rothvoß. *The matching polytope has exponential extension complexity*. Journal of the ACM 64(6), 41:1–41:19, 2017. [DOI](https://doi.org/10.1145/3127497).

13. J. P. Traverso Gianini. *Sparse positive semidefinite cones and matching polytopes: exact quadratic optimization*. Paper II, Preprint 1.0, December 8, 2026. [DOI](https://doi.org/10.5281/zenodo.24988172).
