#include <stdio.h>
#include <stdlib.h>


#define K 3
#define P 11 
#define N 10

typedef struct {
    int degree;
    int coefficient[N];
} Poly;

int modulo(int x) {

  return (x % 11 + 11) % 11;
}

int calculePolynome(int *coef, int deg, int x) {

    int expo = 1;
    int resultat = 0;
    for (int i = 0; i < deg; i++) {
        resultat = modulo(resultat + coef[i] * expo);
        expo = modulo(expo * x);
    }
    return resultat;
}

void encodage(int *coef, int deg, int mot[]) {
  
    for (int i = 0; i < N; i++) {
        int x = i; 
        mot[i] = calculePolynome(coef, deg, x);
    }
}

void applicationDerreur(int *motAvecErreur, int *mot, int e) {
    int erreurRestante = 2;
    int positions[N] = {0};

    // Copier le mot original
    for (int i = 0; i < N; i++)
        motAvecErreur[i] = mot[i];

    // Appliquer exactement 3 erreurs
    while (erreurRestante > 0) {
        int index = (rand() + N) % N;

        if (positions[index] == 0) {  
            motAvecErreur[index] = modulo(mot[index] + e);
            positions[index] = 1;
            erreurRestante--;
        }
    }
}

int moduloInverse(int a, int p) {
    for (int x = 1; x < p; x++) {
        if (modulo(a * x) == 1) {
            return x;
        }
    }
    return -1; 
}

int calculePolynomeDecode(Poly *poly, int x) {

    int expo = 1;
    int resultat = 0;
    for (int i = 0; i < poly->degree; i++) {
        resultat = modulo(resultat + poly->coefficient[i] * expo);
        expo = modulo(expo * x);
    }
    return resultat;
}

void decodage(Poly E, Poly Q, Poly F, int motRecu[], int *messageApresDecodage) {

  // t = (N - K) / 2
  // deg(E) ≤ t
  // deg(Q) ≤ t + K − 1
  // E(0) = 1
  int t = (N - K) / 2;
  
  // Polynome E
  E.degree = t;
  E.coefficient[0] = 1;
  for (int i=1; i<=t; i++) {E.coefficient[i] = 0;}

  // Polynome Q
  Q.degree = t + K - 1;
  for (int i=0; i<Q.degree; i++) {Q.coefficient[i] = 0;}
  
  // Relation Q(i) = E(i)*r(i)
  // La forme du E(x) = 1 + e1·x + e2·x² + e3·x³ -. deg = 3 = t
  // la forme du Q(x) = q0 + q1·x + q2·x² + q3·x³ + q4·x⁴ + q5·x⁵ -. deg = 5 = t+k-1
  // La relatio est Q(i) = E(i) · motRecu[i] -. tjr vrai meme s'il ya des erreurs
  
  // On va construire un system d'equations lineare pour chaq'une des motRecu on utilisant Welch–Berlekamp
  int A[N][N], B[N];
  // chaque ligne de la matrice A va contenir q0+ q1·i+ q2·i²+ q3·i³+ q4·i⁴+ q5·i⁵− e1·i·motRecu[i]− e2·i²·motRecu[i]− e3·i³·motRecu[i]
  // Le tableau va contenir les second partie il sont les 1*motRecu[i]
  for (int i=0; i<N; i++) {
    int col = 0, puissance = 1;
    for (int j=0; j<=Q.degree; j++) {
      A[i][col++] = puissance;
      puissance = modulo(puissance*i);
    }

    puissance = 1;
    for (int j=1; j<=E.degree; j++) {
      A[i][col++] = modulo(-motRecu[i] * puissance);
      puissance = modulo(puissance*i);
    }
    B[i] = modulo(motRecu[i]);
  }
    // resolution du system avec methode de gauss
    int temp[N];
    int pivot = 0;
    for (int c = 0; c < 9; c++) {
      int lignePivot = pivot;
      while (lignePivot < N && A[lignePivot][c] == 0)
        lignePivot++;
      if (lignePivot == N)
        continue;
      // echange avec la ligne pivot
      if (lignePivot != pivot) {
        for (int j = 0; j < 9; j++) {
            temp[j] = A[pivot][j];
            A[pivot][j] = A[lignePivot][j];
            A[lignePivot][j] = temp[j];
          }
        int tmp = B[pivot];
        B[pivot] = B[lignePivot];
        B[lignePivot] = tmp;
      }
      // normalisation du pivot
      int inv = moduloInverse(A[pivot][c], P);
      for (int j = c; j < 9; j++)
        A[pivot][j] = modulo(A[pivot][j]*inv);
      B[pivot] = modulo(B[pivot]*inv);
      // elimination
      for (int i = 0; i < N; i++) {
        if (i != pivot && A[i][c] != 0) {
          int facteur = A[i][c];
          for (int j = c; j < 9; j++)
            A[i][j] = modulo(A[i][j]-facteur*A[pivot][j]);
          B[i] = modulo(B[i]-facteur*B[pivot]);
        }
      }
      pivot++;
    }
    // maintenant le B contient tous les inconnues de E et Q, on va les recupere
    for (int j=0; j<=Q.degree; j++) {
      Q.coefficient[j] = B[j];
    }
    for (int j=1; j<=E.degree; j++) {
      E.coefficient[j] = B[6+j-1];
    }
    // Q(x) ÷ E(x) = f(x) + reste
    // La division commence par le terme de plus haut degré. On réduit progressivement Q(x) jusqu’au degré de E(x)
    // Les coefficients restants deviennent ceux de f(x)
    for (int i=0; i<K; i++) {F.coefficient[i] = 0;}
    for (int i=Q.degree; i>=0; i--) {
      if (Q.coefficient[i] != 0) {
        // on va faire la devision polynomiale F(i)=Q(i)/E(i) -. F(i)=Q(i)*inverseModulaire(E(i))
        int q = Q.coefficient[i] * moduloInverse(E.coefficient[E.degree], P);
        F.coefficient[i - E.degree] = q;
        for (int j=0; j<E.degree; j++) {
          Q.coefficient[i - j] = modulo(Q.coefficient[i - j] - q * E.coefficient[E.degree - j]);
        }
      }
    }

    for (int i=0; i<F.degree; i++) {
      messageApresDecodage[i] = modulo(F.coefficient[i]);
    }
}

void main() {

    int message[K] = {2, 5, 2};
    
    int motDeCode[N];
    
    printf("Message original: ");
    for (int i = 0; i < K; i++) {
        printf("%d ", message[i]);
    }
    printf("\n");
    
    encodage(message, K, motDeCode);
    
    printf("Mot de code encodé: ");
    for (int i = 0; i < N; i++) {
        printf("%d ", motDeCode[i]);
    }
    int motAvecErreur[N];
    
    applicationDerreur(motAvecErreur, motDeCode, 4);

    printf("\n");
    printf("Mot de code erroné: ");
    for (int i = 0; i < N; i++) {
        printf("%d ", motAvecErreur[i]);
    }
    int messageApresDecodage[K];
    Poly Q, E, F;

    decodage(E, Q, F, motAvecErreur, messageApresDecodage);

    printf("\n");
    printf("Message Apres Decodage: ");
    for (int i = 0; i < K; i++) {
      printf("%d ", messageApresDecodage[i]);
    }
    printf("\n");
}