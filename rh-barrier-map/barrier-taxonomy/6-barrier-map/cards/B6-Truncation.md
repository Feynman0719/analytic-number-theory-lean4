# B6 · 유한 창·소수 절단에서 무한 범위로 넘어가는 단계

## 정확한 명제

**Plan A의 두 세 창.** $W_k(u)=(1-|8u-(k+1)|)_+$, $\Delta_k(X)=\sum_n\Lambda(n)W_k(n/X)-X/8$, $D_S(X)=\sum_{k\in S}\Delta_k(X)^2/(16X)$라 하자. $S=\{8,10,14\}$와 $\{8,12,14\}$ 각각에서 실제 폰 망골트 계수에 대해
$$
 \bigl(\exists C\ge0,\ \exists X_0>0,\ \forall X\in\mathbb R,\ X\ge X_0\Rightarrow D_S(X)\le C\bigr)
 \quad\Longleftrightarrow\quad \mathrm{RH}.
$$
창 세 개는 충분하다. 필요한 무한성은 **척도 $X$** 에 있다. 두 세 창 각각의 최댓값은 모든 실수 $64\le X\le2^{20}$에서 별도로 계산했다. 이 구간의 끝점을 넘는 상계는 정리의 좌변에 별도로 필요하다.

**절단을 보존하는 반증.** 임의의 초기 절단 $N$과 $0<\eta<1/2$에 대해 $n\le N$에서는 $a(n)=\Lambda(n)$, $n>N$에서는 $a(n)=(1+n^{-\eta})\Lambda(n)$으로 둔다. 두 계수는 비음수이고 소수 거듭제곱 지지와 $\sum_{n\le x}a(n)\sim x$를 공유한다. 모든 $k\in\{8,10,12,14\}$에서 두 창의 **차이**는 소수정리와 부분합산으로
$$
 \Delta_k^{a}(X)-\Delta_k(X)\sim X^{1-\eta}
 \int_1^2 u^{-\eta}W_k(u)\,du,\qquad X\to\infty
$$
이고 적분은 양수다. 따라서 양쪽 창이 동시에 $O(\sqrt X)$일 수 없다. 유한 관측 $X\le X_{\max}$ 전체를 보존하려면 $N\ge 2X_{\max}$로 잡으면 된다. 이 비교만으로 어느 쪽 창이 그 상계를 위반하는지는 결정되지 않는다.

**Plan B의 큰 약수.** 같은 $W_8$에서 각 $d$마다 적분 밀도를 먼저 뺀 격자 오차를 $J(y)=\sum_{k\ge1}\log k\,W_8(k/y)-y\int_1^2 W_8(u)\log(yu)\,du$라 한다. $d\le X^{4/5}$ 부분의 $o(\sqrt X)$ 손추정 뒤에도 $V(X)=\sum_{d>X^{4/5}}\mu(d)J(X/d)$에 대해 $\exists C,X_0>0,\ \forall X\ge X_0,\ |V(X)|\le C\sqrt X$가 남는다.

**Plan C의 작은 소수.** 임의의 유한 소수 절단 $z\ge2$에 대해 제곱인수 없는 $n$에서 $f_z(n)=(-1)^{\#\{p\mid n:\,p\le z\}}$, 나머지에서 0으로 둔다. 이는 곱셈적이고 $|f_z|=|\mu|$이며, 모든 소수 $p\le z$와 $n\ge1$에서 $f_z(pn)=-\mathbf1_{p\nmid n}f_z(n)$이다. 그러나 모든 소수 $q>z$에서 $\sum_{d\mid q}f_z(d)=2$이다. 작은 소수 재귀만으로 $\mu*1=\delta_1$ 전체를 복원하는 단계의 반례다.

## 1차 출처·정리 번호

Plan A 동치의 정리명은 `RHBlock.three_iff_RH`이며 유한 범위와 교란식은 같은 실험의 「실제 에너지의 유한 구간과 가중치 교란」에 있다. Plan B의 $J$는 임계 블록 보고서의 정의이고, Plan C 반증은 작은 소수 대조군의 $t=0$ 특수화다. 세 결과는 프로젝트 원기록이므로 독자가 대조할 수 있는 선언명 또는 절 제목을 사용했다. [Plan A 동치 원문](../../rh-block-replay.xChYxt/Forward.lean) · [유한 구간과 교란 유도](../../rh-cross-resume.zgJYmM/NUMERICS.md) · [Plan B에서 이어진 중심화 식](../../planA-centered-tail.eLoSJA/REPORT.md) · [Plan C 작은 소수 재귀](../../rh-lowband-2h.dCcQZW/PRIME-MODEL.md)

## 차단하는 논증 부류

유한 척도에서 소수 가중치를 아무리 정확히 맞춰도 이후 척도의 창 오차를 제어하려면 계수의 산술 구조가 더 필요하다. Plan B에서는 $d>X^{4/5}$ 전체의 **부호 있는** 잔여 상계가, Plan C에서는 두 긴 뫼비우스 인수가 동시에 큰 주파수에서 모든 충분히 큰 이진 척도에 균등한 가중 적분 상계가 그 입력이다. Plan C가 검사한 연속 이진 척도 $b=2^{11},\ldots,2^{43}$은 긴 인수 조건의 유한 인증이다. 양화사를 모든 큰 $b$로 바꾸면 새로운 명제가 된다. [Plan C 종료 기록과 남은 적분식](../../rh-plan-c-close.IXS8Ls/PLAN-C.md)

## 인증·문헌 범위

Plan A의 동치는 기존 Lean·nanoda 결과다. 유한 구간의 에너지 최댓값은 두 수치 알고리즘으로 대조했고, 교란의 점근식은 손증명이다. Plan B의 기존 커널 영수증은 적분·표본 등 보조정리에 해당한다. Plan C의 단일 모듈은 기존 가정 아래 검사됐고, 유한 블록은 정수 계산, 작은 소수 대조군은 손증명이다. 실제 계수의 무한 척도 에너지 유계성, Plan B 전체 잔여, Plan C 전체 꼬리의 고정 거듭제곱 절약은 각 실행에서 미해결로 남았다. [Plan B 영수증](../../planB-storage.hJAL0Q/receipts/) · [Plan C 단일 모듈 검증](../../planC-storage.1VTwE0/single-verification.json) · [프로젝트 보관 안내](../../../README.md)
