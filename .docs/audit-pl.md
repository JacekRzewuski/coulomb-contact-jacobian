# Audyt jakobianu dla kontaktów z tarciem Coulomba

[English](audit-en.md) / [Artykuł zbiorczy](../paper/contact-jacobian.pdf) / [Trzy artykuły i wykaz twierdzeń](../paper/README.md) / [Wynik audytu Lean dla v0.7.0](../verification/audit.txt) / [Wcześniejsze prace](../paper/prior-art.md)

**Wersja 0.7.0, 31 grudnia 2026 r.** Punkt 7 omawia [kontrprzykład z twierdzenia 8](../paper/contact-jacobian.md#14-a-two-contact-obstruction-to-clarke-membership). Dowód kompiluje się bez `sorryAx`. Wyznacza pochodną nieważonej funkcji resztowej względem wektora impulsów przed rzutowaniem. [Hipoteza jakobianowa w geometrii algebraicznej](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) dotyczy istnienia odwrotności wielomianowych. Pozostaje poza zakresem tej pracy.

**Dodatkowe wyniki.** Bieżący [audyt](../Audit.lean) obejmuje także [odwrotność jakobianu dla różnych rozkładów ciśnienia](../ContactJacobian/MixedInverse.lean), [widmo przy wszystkich kontaktach na brzegach dysków](../ContactJacobian/Spectrum.lean) i [uwarunkowanie w normie euklidesowej](../ContactJacobian/Conditioning.lean). [Ogólne kryteria odwracalności](../ContactJacobian/Invertibility.lean) korzystają z pierwotnej normy produktowej. Trzy przykłady pokazują [przedział rozwiązań w poślizgu](../ContactJacobian/SlidingInterval.lean), [osobliwość przy granicznej wartości sprzężenia](../ContactJacobian/PressureEndpoint.lean) oraz [sprzeczne warunki na prędkości normalne](../ContactJacobian/NoSolution.lean). Zapis audytu obejmuje też iterację Newtona z dokładnymi krokami i pełny zbiór jakobianów granicznych.

**Zmiana obciążenia.** [Oszacowanie dla dysku](../ContactJacobian/DiskBound.lean) dotyczy odległości euklidesowej także przy przekraczaniu obu granic. Dla ustalonej odpowiedzi i ustalonych kroków warunek $q=\sqrt{1+\mu^2}\lVert I-DR\rVert_2<1$ zapewnia [jednoznaczność rozwiązania dla każdego obciążenia i zależność lipschitzowską](../ContactJacobian/LoadStability.lean). W [przykładzie dwukontaktowym](../ContactJacobian/ContractionExamples.lean) mamy $q=1/2$, choć w zerze wybrana macierz leży poza uogólnionym jakobianem Clarke’a. [Widmo rodziny ze sprzężeniem ciśnień](../ContactJacobian/PressureSpectrum.lean) dotyczy pochodnej przy stałym obciążeniu. Gdy wartości własne się pokrywają, odpowiednie wymiary się sumują.

## 1. Czy HasFDerivAt dowodzi istnienia i postaci pochodnej Frécheta?

**Tak.** [`residual_hasFDerivAt`](../ContactJacobian/Jacobian.lean#L95-L105) wskazuje konkretne ciągłe odwzorowanie liniowe. Ustalamy skorygowaną prędkość swobodną $g$, macierz odpowiedzi $R$, macierz kroków $D$ i współczynnik tarcia $\mu$. Niech $z=x-D(g+Rx)$ oraz $F_g(x)=x-P_\mu(z)$, gdzie $P_\mu$ działa osobno na każdą przesuniętą trójkę współrzędnych. Gdy wszystkie $z_i$ są regularne, twierdzenie oznacza, że

$$
F_g(x+h)=F_g(x)+Jh+o(\|h\|),\qquad J=I-S(I-DR).
$$

Blokami $S$ są odwzorowania `selectedD`. [Dowód lokalny](../ContactJacobian/DiskDerivative.lean#L139-L189) różniczkuje poszczególne wzory i wykazuje, że w otoczeniu badanego punktu obowiązuje właściwy wzór. Następnie stosuje się [pochodną przekształcenia afinicznego](../ContactJacobian/Jacobian.lean#L39-L64) i regułę łańcuchową. Wynik dotyczy dowolnego przyrostu. Nie opiera się na różnicach skończonych.

## 2. Czy w dowodzie występują sorry lub sorryAx?

**Nie wykryto luk.** Plik [`Audit.lean`](../Audit.lean) wypisuje aksjomaty dla 407 publicznych twierdzeń. Osobno sprawdza zależności wszystkich 1342 bezpiecznych deklaracji w 46 modułach, w tym prywatnych lematów. Audyt nie wykrył `sorryAx` ani innych niezatwierdzonych aksjomatów.

Po wykonaniu `lake build` poniższe polecenia w pliku Lean pozwalają sprawdzić dwanaście twierdzeń.

```lean
import ContactJacobian
#print axioms Photon.Contact.Impulse.disk_differentiable_iff
#print axioms Photon.Contact.Frozen.residual_hasFDerivAt
#print axioms Photon.Contact.Frozen.selectedJacobian_scale
#print axioms Photon.Contact.Frozen.residual_differentiable_iff
#print axioms Photon.Contact.Frozen.residual_fderiv
#print axioms Photon.Contact.Frozen.residual_smooth_neighborhood
#print axioms Photon.Contact.AffineResidual.rank_add_irregular_le
#print axioms Photon.Contact.PressureFamily.sharp_pressure
#print axioms Photon.Contact.PressureFamily.system_full_rank
#print axioms Photon.Contact.PressureFamily.robustness
#print axioms Photon.Contact.Frozen.OpposingNormals.opposite_ray_limit
#print axioms Photon.Contact.Frozen.OpposingNormals.normal_column_endpoints
```

Pełny audyt uruchamia polecenie `lake env lean Audit.lean`. [Dokumentacja Lean](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) wyjaśnia znaczenie `sorryAx`. [Opis weryfikacji wersji 0.7.0](../verification/README.md) podaje zakres kontroli i jej ograniczenia. Po użyciu tych samych skompilowanych zależności w Windows i Linuksie wyniki audytu i wszystkie 25 137 wierszy wykazu były identyczne bajt po bajcie. [Porównanie](../verification/README.md#linux-comparison) opisuje też 22 różnice wśród pomocniczych twierdzeń Mathlib przy użyciu różnych zestawów zależności.

## 3. Czy kluczowy wynik przyjęto jako aksjomat?

**Nie.** Dla każdego z dwunastu powyższych twierdzeń Lean podaje wyłącznie `propext`, `Classical.choice` i `Quot.sound`. Są to odpowiednio ekstensjonalność zdań, aksjomat wyboru i zasada utożsamiania elementów równoważnych w typie ilorazowym. Audyt odrzuca każdy inny aksjomat. Jawne założenia wynikają z treści twierdzeń i definicji [`Frozen`](../ContactJacobian/Equation.lean#L19-L27). Model obejmuje od 1 do 64 kontaktów, wspólny nieujemny współczynnik tarcia i trzy dodatnie elementy przekątnej każdego bloku własnego. Zapewnia to dodatniość mianowników we wzorach na kroki. Równoważność nie wymaga różniczkowalności, zerowania się funkcji resztowej, odwracalności ani symetrii. Twierdzenia o postaci pochodnej i o gładkości w otoczeniu zakładają różniczkowalność. Równoważność pozwala ją wywnioskować z warunków na wiersze. [Ogólne twierdzenie afiniczne](../ContactJacobian/ResidualCriterion.lean#L17-L67) obejmuje dowolny skończony zbiór kontaktów bez narzuconych kroków. Każdy kontakt może mieć własny ustalony nieujemny współczynnik tarcia.

## 4. Czy definicja regular jest zbyt restrykcyjna?

Dla **lokalnego odwzorowania dysku** [`disk_differentiable_iff`](../ContactJacobian/DiskDerivative.lean#L261-L273) dowodzi równoważności przy ustalonym $\mu\ge0$. Dla przesuniętego argumentu $(t,n)$, gdzie $t\in\mathbb R^2$, [warunek](../ContactJacobian/DiskDerivative.lean#L55-L58) ma postać

$$
n<0 \quad\text{lub}\quad (n>0 \text{ i } (\mu=0 \text{ lub } \|t\|_2\ne\mu n)).
$$

Obejmuje on zerowy wektor styczny wewnątrz dysku o dodatnim promieniu oraz przypadek bez tarcia przy dodatniej składowej normalnej. Dla **złożonej funkcji resztowej** regularność wszystkich argumentów wystarcza, ale nie zawsze jest konieczna. [`derivative_at_local_switch`](../ContactJacobian/SwitchWitness.lean#L21-L44) sprawdza jeden kontakt przy $R=D=I$, $\mu=1$, $g=(-3,-4,-n)$ oraz $n=0$ lub $5$. Argument ma stałą wartość $(3,4,n)$. Funkcja $F_g$ odejmuje więc od $x$ stały wektor i wszędzie ma pochodną $I$.

[Pełne kryterium dla przesunięcia afinicznego](../ContactJacobian/ResidualCriterion.lean#L98-L124) stosujemy do każdego przyrostu impulsów $h$. Niech $(v_i,w_i)=((I-DR)h)_i$. Przy $n_i=0$ wymagamy $w_i=0$. Na brzegu dysku przy $n_i>0$ i $\mu>0$ wymagamy $t_i^\top v_i=\mu^2 n_i w_i$. W punktach regularnych nie ma dodatkowego warunku. Z wyrażenia $x-F_g(x)$ odzyskujemy wynik rzutowania dla każdego kontaktu, więc załamania w różnych kontaktach nie mogą się wzajemnie znosić.

Przy zerowej składowej normalnej jej wartość po rzutowaniu styka się z obiema granicami dolnymi, zerem i przesuniętą składową normalną. Na brzegu dysku kwadrat długości wektora stycznego po rzutowaniu osiąga jednocześnie dwie granice górne, kwadrat długości wejściowej i kwadrat promienia dysku. [Równość pochodnych](../ContactJacobian/AffineDisk.lean#L34-L119) daje konieczność warunków. W przeciwnym kierunku afiniczność zapewnia, że składowa normalna pozostaje zerowa albo obraz leży w płaszczyźnie podpierającej. W tym drugim przypadku [wzór radialny](../ContactJacobian/AffineDisk.lean#L120-L203) lokalnie opisuje rzutowanie i na dopuszczalnych przyrostach daje wybraną pochodną. Analityczność zapewnia gładkość w jednym otwartym otoczeniu. Dowód wymaga dokładnej tożsamości afinicznej.

**Rząd przesunięcia i zmienna składowa normalna.** Dla $k$ nieregularnych kontaktów [rząd przesunięcia](../ContactJacobian/SwitchRank.lean#L87-L103) $A=I-DR$ nie przekracza $3N-k$. [Sam niski rząd nie wystarcza](../ContactJacobian/CouplingRank.lean#L118-L143) do różniczkowalności. Gdy wszystkie argumenty leżą na brzegach dysków o dodatnich promieniach, [nowa rodzina](../ContactJacobian/ResponsePerturbation.lean#L155-L175) osiąga rząd $2N$ dla $N\ge2$, a pochodna $J=R$ jest dodatnio określona. Ogólna konstrukcja nie ma ograniczenia do 64 kontaktów. [Zgodność z modelem o narzuconych krokach](../ContactJacobian/PressureFamily.lean#L181-L202) wykazano dla 1–64 kontaktów. Dla $2\le N\le64$ oraz $0<\lambda<1$ [`system_full_rank`](../ContactJacobian/ResponsePerturbation.lean#L177-L200) daje w tym samym rozwiązaniu rząd przesunięcia $2N$ i pełny rząd jakobianu funkcji resztowej $3N$. Przy 64 kontaktach wynoszą one odpowiednio 128 i 192.

Po [zmianie sprzężenia składowych normalnych](../ContactJacobian/ResponsePerturbation.lean#L138-L152) i ponownym dobraniu obciążenia można zachować dodatnią określoność i to samo rozwiązanie, lecz utracić różniczkowalność. W [teście kroków diagonalnych](../ContactJacobian/CouplingRank.lean#L71-L112) odpowiedź i obciążenie są ustalone. Pierwszy krok styczny i krok normalny muszą być jednostkowe, a drugi krok styczny jest dowolny.

**Wersja 0.3.0.** W rozwiązaniu, w którym wszystkie argumenty leżą na brzegach dysków o dodatnim promieniu, [cała pochodna jest równa operatorowi odpowiedzi](../ContactJacobian/CriterionExamples.lean#L91-L104). Przy ustalonych obciążeniu i odpowiedzi pomnożenie kroku jednostkowego przez wspólny współczynnik rzeczywisty zachowuje rozwiązanie. [Różniczkowalność zachodzi dokładnie dla współczynnika równego jeden](../ContactJacobian/CriterionExamples.lean#L106-L149). [Artykuł](../paper/contact-jacobian.md#8-moving-pressure-and-a-change-of-step) zawiera też przykład dwuwymiarowego obrazu afinicznego ze zmienną składową normalną.

**Wersja 0.2.0.** [Przykład dwóch kontaktów](../ContactJacobian/CoupledSwitch.lean#L155-L167) daje pochodną w rozwiązaniu, w którym oba argumenty leżą na brzegach dysków o dodatnim promieniu. [Twierdzenie ogólne](../ContactJacobian/CoupledFamily.lean#L196-L218) obejmuje od 1 do 64 kontaktów, w tym [osobne przypadki dla 1, 2, 3, 4 i 5](../ContactJacobian/CoupledFamily.lean#L221-L241). Argument każdego dysku pozostaje na prostej, na której rzutowanie można opisać jednym gładkim wzorem.

## 5. Czy kontakty są rzeczywiście sprzężone?

**Tak.** [`velocity`](../ContactJacobian/Equation.lean#L41-L45) sumuje wkłady wszystkich kontaktów. [Wzór na kolumnę blokową](../ContactJacobian/Jacobian.lean#L81-L91) obejmuje $i\ne j$. W [przykładzie dwóch kontaktów](../ContactJacobian/JacobianExamples.lean#L43-L72) jednostkowe zaburzenie pierwszej składowej stycznej w kontakcie 1 daje w kontakcie 0 kolumnę $(3/25,4/25,1/5)$. W przeciwnym kierunku jednostkowe zaburzenie normalne w kontakcie 0 daje $(1,0,0)$ w kontakcie 1. To konkretne niezerowe oddziaływania między kontaktami. Model dopuszcza też układ bez sprzężeń.

Gdy wszystkie argumenty leżą na brzegach dysków o dodatnim promieniu, każda uporządkowana para różnych kontaktów daje [kolumnę](../ContactJacobian/CoupledFamily.lean#L183-L192) $(0,1/2,0)$ rzeczywistej pochodnej. Dla 2, 3, 4 i 5 kontaktów daje to odpowiednio 2, 6, 12 i 20 takich kolumn. Przy jednym kontakcie pochodna jest identycznością. W [przypadku mieszanym](../ContactJacobian/CoupledSwitch.lean#L171-L190) tylko kontakt na brzegu dysku o dodatnim promieniu otrzymuje niezerowy wkład. Macierz odpowiedzi pozostaje symetryczna i dodatnio określona, natomiast pochodna nie jest symetryczna.

## 6. Na czym polega dokładność modelu Coulomba?

[`disk`](../ContactJacobian/Projection.lean#L19-L50) zastępuje przesuniętą składową normalną przez $n_+=\max(0,n)$, po czym rzutuje wektor styczny na kołowy dysk o promieniu $\mu n_+$. Obliczenia dotyczą liczb rzeczywistych. Nie stosuje się wygładzania, wielokątnego przybliżenia ani zamrożenia promienia. [`disk_nearest`](../ContactJacobian/Projection.lean#L233-L237) porównuje punkty dopuszczalne o **tej samej** ustalonej składowej normalnej. Rzut na cały trójwymiarowy stożek może ją zmieniać. Oddzielny test stożkowy i ważona miara błędu nie wchodzą do $F_g$. Dowód dotyczy wskazanego prawa dyskretnego. Zgodność z doświadczeniem i implementacją zmiennoprzecinkową wymaga osobnego sprawdzenia.

## 7. Czy uwzględniono obie granice przełączania?

| Przesunięty argument | Przyczyna braku pochodnej lokalnej | Wybrane odwzorowanie lokalne |
|---|---|---|
| $n=0$, dowolne $t$ | Przy zmianie składowej normalnej na wyjściu pojawia się załamanie $\max(0,s)$. | Zerowe |
| $n>0$, $\mu>0$, $\|t\|_2=\mu n$ | Po zastąpieniu $n$ przez $n-s$ promień wyniku maleje lokalnie o $\mu\max(0,s)$. | Identycznościowe |

Zobacz [oba dowody braku różniczkowalności](../ContactJacobian/DiskDerivative.lean#L192-L259), [wybór przy równości](../ContactJacobian/DiskDerivative.lean#L73-L79) i [test sprzężony](../ContactJacobian/JacobianExamples.lean#L73-L84). Wybór macierzy jest określony również na granicy. [Przykład z dwoma kontaktami](../ContactJacobian/OpposingNormals.lean#L65-L106) pokazuje, jak niezależne wybory lokalne mogą naruszyć warunek dotyczący całej macierzy.

Niech $u$ oznacza pierwszą składową styczną impulsu w kontakcie 0. Przesunięte składowe normalne wynoszą $u/4$ i $-u/4$. Różnica ich części dodatnich wynosi $u/4$. Dlatego różnica wierszy normalnych każdego klasycznego jakobianu funkcji resztowej daje $-1/4$ dla jednostkowego przyrostu $u$. [Przejście do granicy i do domkniętej otoczki wypukłej](../ContactJacobian/ClarkeCounterexample.lean#L18-L59) zachowuje ten warunek. Oba kontakty muszą korzystać z tego samego ciągu impulsów. [Dla obu półprostych](../ContactJacobian/ClarkeCounterexample.lean#L94-L121) otrzymujemy w tej samej kolumnie [pary składowych normalnych](../ContactJacobian/ClarkeCounterexample.lean#L123-L139) $(-1/4,0)$ i $(0,1/4)$. Dla wybranej macierzy jednostkowej para wynosi $(0,0)$, więc różnica jest równa zeru. [Kontrprzykład](../ContactJacobian/ClarkeCounterexample.lean#L151-L160) potwierdza lokalny warunek Lipschitza, wskazuje osiągalny jakobian i wyklucza wybraną macierz ze zbioru granic klasycznych jakobianów oraz z uogólnionego jakobianu Clarke’a. [Dowód dla metody Newtona](../ContactJacobian/NewtonStep.lean) pokazuje ponadto, że dla tych danych wybrana macierz jest odwracalna w każdym punkcie, a jedyny dokładny krok prowadzi do zera.

Do wykluczenia macierzy jednostkowej wystarczają dwie wcześniejsze półproste. W wersji 0.7.0 [wyznaczono wszystkie cztery granice](../ContactJacobian/FourLimits.lean) w zerze. Ich [trójwymiarowa otoczka wypukła](../ContactJacobian/ClarkeSimplex.lean) po zrzutowaniu na dwie składowe normalne daje odcinek. [Odległość od macierzy jednostkowej](../ContactJacobian/ClarkeDistance.lean) wynosi $\sqrt{2}/8$ w normie operatorowej indukowanej przez normę euklidesową na wszystkich sześciu współrzędnych. Dowód wskazuje macierz, która osiąga tę odległość.

Przy zerowym obciążeniu [tożsamość radialna](../ContactJacobian/Radial.lean) daje $J(x)x=F(x)$. Dla ogólnych ustalonych danych afinicznych [oszacowanie kwadratowe](../ContactJacobian/NewtonRemainder.lean) dotyczy błędu $F(x+h)-F(x)-J(x+h)h$ w dowolnym punkcie bazowym. Nie wymaga przynależności do uogólnionego jakobianu Clarke’a. Dowód zbieżności wymaga dodatkowo wspólnego ograniczenia norm macierzy odwrotnych w otoczeniu rozwiązania.

W [twierdzeniu 25](../paper/contact-jacobian.md#32-local-quadratic-newton-convergence) należy sprawdzić, czy [macierz układu liniowego](../ContactJacobian/NewtonIteration.lean#L18-L54) wyznaczono w bieżącym punkcie. Oszacowanie $\lVert v\rVert\le B\lVert J(x)v\rVert$ obowiązuje dla każdego wektora, a odwracalność zapewnia jednoznaczność poprawki. Dla $BCr<1$ błąd maleje co najmniej geometrycznie. Każdy kolejny błąd jest ograniczony przez $BC$ razy kwadrat poprzedniego. Start w rozwiązaniu daje ciąg stały.

## 8. Co pozostaje niezmienne przy dodatnim skalowaniu?

Mnożymy **wszystkie współrzędne obu wektorów** $g$ i $x$ przez ten sam czynnik $s>0$. Parametry układu oraz przyrost, na którym porównujemy odwzorowania, pozostają ustalone. [Argument i wartość funkcji resztowej](../ContactJacobian/Equation.lean#L130-L144) mnożą się przez $s$. [Wybór lokalny](../ContactJacobian/DiskDerivative.lean#L62-L71) oraz [pełne odwzorowanie liniowe](../ContactJacobian/Jacobian.lean#L107-L110) spełniają $S(sz)=S(z)$ i $J(sg,sx)=J(g,x)$ także na obu granicach. Twierdzenie nie obejmuje zerowego lub ujemnego mnożnika, różnych mnożników ani skalowania wyłącznie impulsu.

## 9. Co odwracalność mówi o rozwiązaniach?

Dla wskazanych rozwiązań pierwotnej rodziny, w których każde ciśnienie wynosi 0 lub 1, twierdzenia `solve_jac` i `jac_solve` sprawdzają oba porządki składania odwzorowań. Rząd jakobianu wynosi $3N$ dla każdego takiego układu ciśnień. Gdy wszystkie ciśnienia wynoszą 1, wskaźnik uwarunkowania w normie euklidesowej wynosi $N+1$ dla $2\le N\le64$. Dla jednego kontaktu obie wartości ciśnienia dają wskaźnik 1. W rodzinie z rzutem na płaszczyznę waga $1/(N+1)$ w każdym bloku poza przekątną daje wskaźnik 2 dla wszystkich $N\ge2$. Zmianę normy opisuje `euclidean_sq`, a normy operatorowe definiujące wskaźnik można sprawdzić w `Condition₂`. Oba ogólne warunki wystarczające korzystają z normy produktowej.

Na [przedziale poślizgu](../ContactJacobian/SlidingInterval.lean#L62-L117) rozwiązania nie są izolowane, a ich jakobiany są osobliwe mimo dodatnio określonej macierzy odpowiedzi. Przy [jednostkowym sprzężeniu](../ContactJacobian/PressureEndpoint.lean#L35-L96) można przenosić ciśnienie między kontaktami bez zmiany prędkości. W [przykładzie bez tarcia](../ContactJacobian/NoSolution.lean#L14-L66) suma prędkości normalnych wyklucza istnienie rozwiązania. [Porównanie z literaturą](../paper/prior-art.md#inverses-conditioning-and-solution-sets) omawia wcześniejsze przykłady ciągłych rodzin rozwiązań i warunek kinematyczny.

Dla [jednego kontaktu z dwiema składowymi stycznymi](../ContactJacobian/OneSite.lean) najpierw sprawdzamy [redukcję do równania skalarnego](../ContactJacobian/SlipRoots.lean), a następnie [liczbę rozwiązań](../ContactJacobian/SlipCounts.lean). Redukcja obejmuje wszystkie impulsy przed rzutowaniem. W [pierwotnym przykładzie](../ContactJacobian/SlipInterval.lean) przy jednostkowym współczynniku tarcia rozwiązania tworzą odcinek domknięty. Pochodna ma rząd dwa we wnętrzu odcinka i nie istnieje na jego końcach. [Porównania z dwoma modelami płaskimi](../ContactJacobian/PlanarSlip.lean) dotyczą równoważności rozwiązań dla wskazanych danych.

W tej rodzinie przy ścisłym poślizgu [wyznacznik jakobianu](../ContactJacobian/SlipDerivative.lean) znika dokładnie wtedy, gdy rozwiązanie nie jest izolowane. W [przykładzie z trzema rozwiązaniami](../ContactJacobian/ThreeRoots.lean#L11-L73) przy $\mu=5/4$ dwa różne rozwiązania regularne mają odwracalne jakobiany dla tych samych danych. Lokalna odwracalność nie zapewnia zatem globalnej jednoznaczności.

[Twierdzenie 26](../ContactJacobian/NewtonContact.lean#L80-L135) wykorzystuje gładkość całej funkcji resztowej w otoczeniu rozwiązania, w którym istnieje pochodna. Wybrana macierz jest tam równa pochodnej. Dla odwracalnego jakobianu w rozwiązaniu ciągłość odwracania macierzy daje wspólne ograniczenie $\lVert F'(x_*)^{-1}\rVert+1$. Obejmuje to wszystkie układy ciśnień równych 0 lub 1. [Oba przedziały rozwiązań](../ContactJacobian/NewtonObstructions.lean) wykluczają lokalną jednoznaczność. Dowód nie podaje liczbowej wartości promienia.

Klasyfikację rozwiązań przedstawiono w [rozdziałach 17–25 artykułu](../paper/contact-jacobian.md#17-an-explicit-inverse-for-every-pressure-mask), a zbieżność metody Newtona w [rozdziałach 32–33](../paper/contact-jacobian.md#32-local-quadratic-newton-convergence). Kontrolę można powtórzyć na źródłach wersji 0.7.0. Zapis audytu obejmuje wszystkie 173 twierdzenia dodane od wersji 0.5.0.

[Autorstwo i zależności](../paper/credits.md) rozróżniają dowody projektu w Lean, wcześniejsze wyniki matematyczne i twierdzenia z bibliotek.
