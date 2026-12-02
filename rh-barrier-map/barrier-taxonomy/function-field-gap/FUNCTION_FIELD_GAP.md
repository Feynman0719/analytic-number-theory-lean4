# 곡선 RH에서 정수로 옮길 때 빠지는 양성

**3단계 마감 · 2026-11-30.** 유한체 곡선에서는 점 개수를 주는 Frobenius와 부호가 정해진 교차형식이 같은 기하 위에 있다. 정수 제타의 명시공식도 소수와 영점을 정확히 연결한다. 옮겨야 할 추가 구조는 그 공식의 이차형식을 모든 허용 시험함수에서 양수 또는 0으로 만드는 **기하학적 짝짓기**다. 곡선 정리와 Hasse–Weil 상계의 Lean 재구현은 승인대로 중복 종료했다. 아래 교차이론은 고전적 증명 경로이며, 확인한 외부 Lean 구현은 에탈 코호몰로지 경로를 쓴다. [외부 정리와 채택 기록](../rtools-survey.x377av/REPORT.md)

## 곡선에서 부호가 나오는 계산

$C/\mathbb F_q$를 매끄럽고 사영이며 기하학적으로 기약인 종수 $g$의 곡선으로 둔다. $\overline{\mathbb F}_q$ 위의 곱면 $C\times C$에서 $H,V$는 두 섬유류, $\Gamma_n$은 $q$-Frobenius의 $n$차 반복 그래프, $\Gamma_0=\Delta$는 대각선이다. $D^\circ=D-(D\cdot V)H-(D\cdot H)V$로 섬유 성분을 빼면 Hodge 지표 정리에 의해 $\langle D^\circ,E^\circ\rangle=-D^\circ\cdot E^\circ$가 수치적 동치류 위의 양의 내적이다. 이는 Castelnuovo–Severi 부등식 $D^2\le2(D\cdot H)(D\cdot V)$의 부호다. [Hallouin–Perret, §1, 식 (1)·보조정리 3](https://arxiv.org/pdf/1409.2357)

$n\ge1$과 $N_n=\#C(\mathbb F_{q^n})$에 대해 $\Delta\cdot\Gamma_n=N_n$이다. 위 내적에서
$$
\|\Delta^\circ\|^2=2g,\qquad \|\Gamma_n^\circ\|^2=2gq^n,\qquad
\langle\Delta^\circ,\Gamma_n^\circ\rangle=1+q^n-N_n .
$$
따라서 Cauchy–Schwarz는 **모든** $n$에서 $|1+q^n-N_n|\le2gq^{n/2}$를 준다. 추적 공식의 왼쪽 차이는 $H^1$의 Frobenius 고유값에 대한 $\sum_{j=1}^{2g}\alpha_j^n$이다. 모든 거듭제곱합의 상계로 $\max_j|\alpha_j|\le\sqrt q$를 얻고, 쌍대성 $\alpha\leftrightarrow q/\alpha$로 각 $|\alpha_j|=\sqrt q$가 따른다. $Z_C(T)$의 분자 영점은 $T=1/\alpha_j$여서 그 절댓값은 $q^{-1/2}$이다. [교차 계산](https://arxiv.org/pdf/1409.2357) · [점 개수·쌍대성의 Lean 명제](https://github.com/formal-arithmetic-geometry/weil-conjectures/blob/68900a4574c3b86ccb7c9a3a6b88b6fe7a61162e/Submission.lean)

## 정수에서 대응하는 식과 구조적 공백

| 단계 | 유한체 곡선 | $\operatorname{Spec}\mathbb Z$에서 필요한 대응 |
|---|---|---|
| 자기곱과 대응 | 공통 상수체 위의 곱면에는 대각선, 두 섬유, 서로 다른 Frobenius 그래프가 있다. | $\mathbb Z\otimes_{\mathbb Z}\mathbb Z\simeq\mathbb Z$이므로 통상적 자기 섬유곱은 다시 $\operatorname{Spec}\mathbb Z$이고 두 사영도 일치한다. 이 구성으로는 그래프들의 교차수를 계산할 독립된 두 방향이 생기지 않는다. |
| 추적 | 하나의 Frobenius가 모든 $N_n$을 생성한다. | 각 소수에서 잉여체의 Frobenius가 있고 명시공식에는 $p^m$마다 $m\log p$가 나타난다. 이 국소 자료와 무한소수점의 감마 항을 함께 실현하는 전역 작용 및 그 영점 스펙트럼이 필요하다. |
| 양성 | 두 섬유 성분을 뺀 뒤 음의 교차곱이 내적이 된다. | 중심 Mellin 변환 $G(s)=\int_{\mathbb R}g(u)e^{(s-1/2)u}\,du$에 대해 $Q_\zeta(g)=\sum_\rho G(\rho)\overline{G(1-\bar\rho)}$를 쓴다. 중복도를 세고 $g$를 매끄러운 콤팩트 지지 함수, $G(0)=G(1)=0$으로 잡으면 극 항이 사라진다. 명시공식은 이를 소수·감마 항으로 표현한다. 기하적 이전에 필요한 것은 $Q_\zeta(g)\ge0$를 보장하는 내적이다. 극 항 소거 자체에는 그 부호 정보가 없다. |

Connes–Consani–Marcolli는 아델류 공간에서 이델류군의 작용과 추적 공식을 구성해 Weil 짝짓기에 대응시켰다. 그 틀에서 전역 양성은 RH와 동치인 조건으로 남는다. Deninger의 동역학에서는 소수 $p$에 주기 $\log p$의 닫힌 궤도를 대응시킨다. 양의 내적과 흐름의 생성자 $\Theta$가 $\langle\Theta v,w\rangle+\langle v,\Theta w\rangle=\langle v,w\rangle$를 만족하고 영점들이 그 고유값으로 실현되면, 고유벡터에 대입해 $\Re\rho=1/2$를 얻는다. **구조적 공백은 추적 항의 대응에서 이 양의 내적과 수반 관계로 넘어가는 단계**다. 이 두 프로그램의 대응을 곡선의 지표 정리처럼 바로 사용할 수는 없다. [Connes–Consani–Marcolli, §§2·6·7](https://arxiv.org/pdf/math/0703392) · [Connes–Consani, 명시공식·양성 판정 부록](https://arxiv.org/abs/2006.13771) · [Deninger, §1](https://www.mat.univie.ac.at/~esiprpr/Zetaproc/deninger.pdf)
