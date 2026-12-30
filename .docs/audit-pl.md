# Audyt jakobianu dla kontaktów z tarciem Coulomba

[English](audit-en.md) / [Artykuł](../paper/contact-jacobian.pdf) / [Wynik audytu Lean](../verification/audit.txt) / [Wcześniejsze prace](../paper/prior-art.md)

**30 grudnia 2026 r.** Dowód kompiluje się bez `sorryAx`. Wyznacza pochodną nieważonej funkcji resztowej względem wektora impulsów przed rzutowaniem. [Hipoteza jakobianowa w geometrii algebraicznej](https://encyclopediaofmath.org/wiki/Jacobian_conjecture) dotyczy istnienia odwrotności wielomianowych. Pozostaje poza zakresem tej pracy.

## 1. Czy HasFDerivAt dowodzi istnienia i postaci pochodnej Frécheta?

**Tak.** [`residual_hasFDerivAt`](../ContactJacobian/Jacobian.lean#L95-L105) wskazuje konkretne ciągłe odwzorowanie liniowe. Ustalamy skorygowaną prędkość swobodną $g$, macierz odpowiedzi $R$, macierz kroków $D$ i współczynnik tarcia $\mu$. Niech $z=x-D(g+Rx)$ oraz $F_g(x)=x-P_\mu(z)$, gdzie $P_\mu$ działa osobno na każdą przesuniętą trójkę współrzędnych. Gdy wszystkie $z_i$ są regularne, twierdzenie oznacza, że

$$
F_g(x+h)=F_g(x)+Jh+o(\|h\|),\qquad J=I-S(I-DR).
$$

Blokami $S$ są odwzorowania `selectedD`. [Dowód lokalny](../ContactJacobian/DiskDerivative.lean#L139-L189) różniczkuje poszczególne wzory i wykazuje, że w otoczeniu badanego punktu obowiązuje właściwy wzór. Następnie stosuje się [pochodną przekształcenia afinicznego](../ContactJacobian/Jacobian.lean#L39-L64) i regułę łańcuchową. Wynik dotyczy dowolnego przyrostu. Nie opiera się na różnicach skończonych.

## 2. Czy w dowodzie występują sorry lub sorryAx?

**Nie wykryto luk.** [`Audit.lean`](../Audit.lean) wypisuje aksjomaty dla 145 publicznych twierdzeń. Osobno sprawdza zależności wszystkich 485 bezpiecznych deklaracji w dziesięciu modułach projektu, w tym prywatnych lematów. W żadnym z tych sprawdzeń nie pojawia się `sorryAx`. Kod źródłowy w repozytorium kompiluje się bez tego aksjomatu.

Po wykonaniu `lake build` poniższe polecenia w pliku Lean pozwalają sprawdzić trzy główne twierdzenia.

```lean
import ContactJacobian
#print axioms Photon.Contact.Impulse.disk_differentiable_iff
#print axioms Photon.Contact.Frozen.residual_hasFDerivAt
#print axioms Photon.Contact.Frozen.selectedJacobian_scale
```

Pełny audyt uruchamia polecenie `lake env lean Audit.lean`. [Dokumentacja Lean](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) wyjaśnia znaczenie `sorryAx`. [Opis weryfikacji](../verification/README.md) podaje zakres kontroli i jej ograniczenia.

## 3. Czy kluczowy wynik przyjęto jako aksjomat?

**Nie.** Dla każdego z trzech powyższych twierdzeń Lean podaje wyłącznie `propext`, `Classical.choice` i `Quot.sound`. Są to odpowiednio ekstensjonalność zdań, aksjomat wyboru i zasada utożsamiania elementów równoważnych w typie ilorazowym. Audyt odrzuca każdy inny aksjomat. Jawne założenia wynikają z treści twierdzeń i definicji [`Frozen`](../ContactJacobian/Equation.lean#L19-L27). Model obejmuje od 1 do 64 kontaktów, wspólny nieujemny współczynnik tarcia i trzy dodatnie elementy przekątnej każdego bloku własnego. Zapewnia to dodatniość mianowników we wzorach na kroki. Nie zakłada się istnienia pochodnej, odwracalności macierzy, symetrii ani zbieżności.

## 4. Czy definicja regular jest zbyt restrykcyjna?

Dla **lokalnego odwzorowania dysku** [`disk_differentiable_iff`](../ContactJacobian/DiskDerivative.lean#L261-L273) dowodzi równoważności przy ustalonym $\mu\ge0$. Dla przesuniętego argumentu $(t,n)$, gdzie $t\in\mathbb R^2$, [warunek](../ContactJacobian/DiskDerivative.lean#L55-L58) ma postać

$$
n<0 \quad\text{lub}\quad (n>0 \text{ i } (\mu=0 \text{ lub } \|t\|_2\ne\mu n)).
$$

Obejmuje on zerowy wektor styczny wewnątrz dysku o dodatnim promieniu oraz przypadek bez tarcia przy dodatniej składowej normalnej. Dla **złożonej funkcji resztowej** regularność wszystkich argumentów wystarcza, ale nie zawsze jest konieczna. [`derivative_at_local_switch`](../ContactJacobian/SwitchWitness.lean#L21-L44) sprawdza jeden kontakt przy $R=D=I$, $\mu=1$, $g=(-3,-4,-n)$ oraz $n=0$ lub $5$. Argument ma stałą wartość $(3,4,n)$. Funkcja $F_g$ odejmuje więc od $x$ stały wektor i wszędzie ma pochodną $I$. Ogólne kryterium różniczkowalności złożenia na granicach pozostaje do ustalenia.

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

Zobacz [oba dowody braku różniczkowalności](../ContactJacobian/DiskDerivative.lean#L192-L259), [wybór przy równości](../ContactJacobian/DiskDerivative.lean#L73-L79) i [test sprzężony](../ContactJacobian/JacobianExamples.lean#L73-L84). Wybór macierzy jest określony również na granicy. Nie wykazano ogólnego twierdzenia o przynależności do uogólnionego jakobianu Clarke’a.

## 8. Co pozostaje niezmienne przy dodatnim skalowaniu?

Mnożymy **wszystkie współrzędne obu wektorów** $g$ i $x$ przez ten sam czynnik $s>0$. Parametry układu oraz przyrost, na którym porównujemy odwzorowania, pozostają ustalone. [Argument i wartość funkcji resztowej](../ContactJacobian/Equation.lean#L130-L144) mnożą się przez $s$. [Wybór lokalny](../ContactJacobian/DiskDerivative.lean#L62-L71) oraz [pełne odwzorowanie liniowe](../ContactJacobian/Jacobian.lean#L107-L110) spełniają $S(sz)=S(z)$ i $J(sg,sx)=J(g,x)$ także na obu granicach. Twierdzenie nie obejmuje zerowego lub ujemnego mnożnika, różnych mnożników ani skalowania wyłącznie impulsu.

[Autorstwo i zależności](../paper/credits.md) rozróżniają dowody projektu w Lean, wcześniejsze wyniki matematyczne i twierdzenia z bibliotek.
