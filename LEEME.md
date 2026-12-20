# Núcleos positivos con punto base y crecimiento de bolas en $\mathrm{SL}_4(\mathbb Z)$

[Artículo en inglés](article.pdf) · [Guía de la demostración](PROOF.md) · [Instrucciones de verificación](VERIFY.md)

**[Carmen Esteban](https://orcid.org/0009-0009-8062-5492)** · [Prepublicación en Zenodo](https://doi.org/10.5281/zenodo.25434177) · [Cita bibliográfica](CITATION.bib)

## Qué se demuestra

Lai y Liu trabajan con ciertas funciones que asignan un coste a cada elemento de un grupo. Su método combina dos propiedades. Una familia de núcleos positivos satisface las tres identidades de la página 1. Además, el número de elementos de coste como máximo $R$ se acota por $\exp(cR+b)$ para todo $R\ge0$, con las mismas constantes $c\ge0$ y $b$.

**En el grupo de matrices enteras de tamaño cuatro con determinante uno, ambas propiedades son incompatibles.** El coste puede estar definido únicamente en matrices enteras. Para cada par de constantes habrá un radio en el que falla la cota. El teorema permite que una bola sea infinita.

La consecuencia de la página 9 precisa dónde se detiene el método. En las medias de Fejér consideradas por Lai y Liu, el término constante basta para impedir que la suma de las potencias de los valores absolutos converja tras retirar cualquier conjunto finito. Esto ocurre para todo exponente positivo.

## Cómo leer el argumento

1. **Página 2.** Comprobar la desigualdad para dos listas. Se cuentan pares ordenados y se admiten repeticiones.
2. **Páginas 3 a 5.** Las dos construcciones de matrices dan $A(t^2)\le(199/100)A(t)+C$. Al pasar de $t$ a $t^2$, el logaritmo se duplica. La distancia entre $199/100$ y $2$ es decisiva.
3. **Páginas 5 a 8.** El promedio construye una función nueva en matrices reales. La demostración transfiere el recuento mediante retornos a un conjunto pequeño. Este paso evita suponer que la función original se extiende a las matrices reales.
4. **Páginas 10 a 13.** Contrastar las dos vías para obtener la estimación geométrica, las hipótesis de Lean y las referencias.

El resultado es compatible con el trabajo de Lai y Liu en dimensión tres. Sigue abierta la cuestión de las propiedades de aproximación OAP, CBAP y CCAP para $p=4$ en dimensión cuatro en el marco estudiado.

## Cómo verificarlo

Para examinar los ocho enunciados principales y sus dependencias sin instalar nada, consultar la [salida de Lean](AUDIT.txt).

Con Git, Python 3.10 o posterior y Lean 4.30.0, ejecutar desde una copia limpia del paquete

```sh
python3 examples.py
python3 verify.py
```

El primer programa comprueba ejemplos con aritmética exacta. El segundo compila los módulos con Mathlib, consulta los axiomas de las declaraciones y exige que Lean rechace una alteración falsa. El mensaje de error del control negativo solo es esperable al final, seguido de `NEGATIVE_CONTROL_OK`. Véanse [las instrucciones completas](VERIFY.md).

Lean comprueba las deducciones a partir de hipótesis explícitas. La existencia de los datos geométricos iniciales se justifica en el artículo mediante referencias externas. Para las medias de Fejér, la identificación del término constante y el signo de los coeficientes se demuestran en el texto y se introducen como hipótesis en Lean. La página 13 recoge la atribución, el uso de herramientas de IA y el estado de revisión.
