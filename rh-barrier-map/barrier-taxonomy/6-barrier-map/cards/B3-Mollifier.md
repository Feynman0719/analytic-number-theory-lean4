# B3 · 고정 길이 지수에서의 몰리파이어 변분 한계

## 정확한 명제

길이 지수 $\theta>0$를 고정하고 $T\to\infty$로 보낸다. $M_T(s)=\sum_{n\le T^\theta} a_T(n)n^{-s}$에서 $a_T(1)=1$이며 모든 $\varepsilon>0$에 대해 $|a_T(n)|\le C_\varepsilon n^\varepsilon$라 하자. 계수는 $T$에 따라 선택할 수 있고 성장 상수는 $T$에 균등하다. 변분의 대상은
$$
 I_T(M_T)=\frac1T\int_T^{2T}
 \left|1-\zeta(1/2+it)M_T(1/2+it)\right|^2\,dt
$$
이다. 절대상수 $c>0$가 존재하여 모든 고정 $\theta>0$와 위 계수족에 대해 $\liminf_{T\to\infty} I_T(M_T)\ge c/\theta$이다.

$0<\theta<1/2$에서는 하한이 $1/\theta$로 날카롭다. 모든 허용 계수족에 대해 $\liminf I_T\ge 1/\theta$이고, $a_T(n)=\mu(n)(1-\log n/\log T^\theta)$를 택하면 $I_T\to1/\theta$이다. 따라서 이 범위에서는 최적값과 그것을 점근적으로 달성하는 계수를 모두 안다.

## 1차 출처·정리 번호

Radziwiłł, *Limitations to mollifying $\zeta(s)$*, 식 (1)과 **Theorem 1**이 모든 고정 길이 지수에서의 무조건 하한을 준다. **Proposition B**(Soundararajan)와 §1의 $L_\theta$ 평균값을 결합하면 짧은 길이의 최적값을 얻는다. [저자 원문 pp. 1–2](https://www.math.mcgill.ca/radziwill/molliff43.pdf)

## 차단하는 논증 부류

길이 $T^\theta$와 위 정규화를 유지한 채 계수를 최적화해 임계선에서 $1-\zeta M_T$의 평균제곱을 $o(1)$로 만드는 단계는 실패한다. 장벽의 하한은 **근사 오차**에 걸린다. Levinson의 선 위 영점 비율은 이동한 직선에서 제타와 도함수의 조합을 넣은 다른 모멘트에서 나오므로 $1/\theta$를 그 비율의 상한으로 옮길 수 없다. $\theta=\theta(T)\to\infty$도 위 양화 범위를 벗어난다. [Young, 식 (1.1)·정리 1](https://arxiv.org/pdf/1002.4403)

## 인증·문헌 범위

문헌 카드. 실제 $\zeta$의 평균값, 최적 계수의 점근식, 모든 고정 길이에 대한 하한은 위 원문에 의존한다. 이 지도에서 집계한 로컬 인증은 0건이다.
