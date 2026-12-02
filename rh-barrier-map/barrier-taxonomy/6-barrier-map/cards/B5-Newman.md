# B5 · de Bruijn–Newman 상수와 음의 열시간 섭동

## 정확한 명제

Rodgers–Tao의 정규화에서 $u\ge0$에 대해
$$
\Phi(u)=\sum_{n\ge1}(2\pi^2 n^4 e^{9u}-3\pi n^2 e^{5u})e^{-\pi n^2 e^{4u}},\qquad
H_t(z)=\int_0^\infty e^{tu^2}\Phi(u)\cos(zu)\,du .
$$
$H_0(z)=\xi(1/2+iz/2)/8$이다. $\mathcal R(F)$를 $\forall z\in\mathbb C,\ F(z)=0\Rightarrow\Im z=0$으로 정의하면, 유일한 실수 $\Lambda$에 대해 $\forall t\in\mathbb R,\ \mathcal R(H_t)\iff t\ge\Lambda$이고 $\Lambda\ge0$이다. 따라서 **모든** $\varepsilon>0$에 대해 $\exists z\in\mathbb C,\ H_{-\varepsilon}(z)=0,\ \Im z\ne0$이다.

커널의 술어 $P$와 코사인 변환 $\mathcal C(K)(z)=\int_0^\infty K(u)\cos(zu)\,du$를 생각하자. $K_\varepsilon=e^{-\varepsilon u^2}\Phi$ ($\varepsilon\ge0$)로 두면 다음 두 조건은 동시에 성립할 수 없다.

1. 어떤 $\delta>0$에 대해 모든 $0\le\varepsilon<\delta$에서 $P(K_\varepsilon)$이다.
2. 이 가족의 모든 커널 $K$에 대해 $P(K)\Rightarrow\mathcal R(\mathcal C(K))$이다.

실제로 $0<\varepsilon<\delta$ 하나를 택하면 $\mathcal C(K_\varepsilon)=H_{-\varepsilon}$이고 $-\varepsilon<0\le\Lambda$이다. 이 부호가 섭동 불가 명제의 핵심이다.

## 1차 출처·정리 번호

Newman, *Fourier Transforms with Only Real Zeros* (1976), 정리 3이 실영점 매개변수의 경계를 준다. 위 식의 시간 부호와 변수 배율은 Rodgers–Tao, *The de Bruijn–Newman constant is non-negative*, §1 식 (1)–(4)에 맞췄고, 같은 논문의 정리 1이 $\Lambda\ge0$을 증명한다. [Newman 원문](https://sites.math.northwestern.edu/~auffing/papers/Newman.pdf) · [Rodgers–Tao 원문](https://arxiv.org/pdf/1801.05914)

## 차단하는 논증 부류

$\Phi$에서 실영점성을 증명하는 데 쓰인 가정이 작은 가우스 감쇠 뒤에도 전부 유지되고 증명도 그 모든 커널에 통하면, 위 두 조건의 모순이 생긴다. 양의 시간 방향만 다루는 논증이나 $\Phi$ 고유의 산술 항등식을 쓰는 논증에는 이 반증이 적용되지 않는다. $t=0$의 실영점성에는 별도 상계 $\Lambda\le0$가 필요하다.

## 인증·문헌 범위

임계값 특성과 $\Lambda\ge0$은 문헌 인용이다. 섭동 불가 명제는 두 문헌 정리와 적분의 시간 이동에서 얻은 위의 따름명제다. B5의 로컬 Lean·nanoda 인증은 0건이다.
