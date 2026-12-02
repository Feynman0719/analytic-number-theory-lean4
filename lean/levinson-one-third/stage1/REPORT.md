# Levinson–Littlewood 환원 · Stage 1

`Levinson.levinson_littlewood`의 결론은 Mathlib의 리만 제타 함수에 대한
$$
  1-\frac{\log c}{R}\ \le\ \liminf_{T\to\infty}\frac{N_0(T)}{N(T)} .
$$
고정한 $R>0$, $0<\theta<1/2$, $c>0$에서 해석적 입력은 `BlockMoments R θ Polynomial.X c`의 두 필드다. $N$과 $N_0$ 모두 $0<\Im\rho<T$인 열린 임계띠 영점을 해석적 중복도로 센다. $N_0$는 $\Re\rho=1/2$인 점만 합산한다. $N(T)\to\infty$도 증명했다. [전체 영점 정의](ZeroCounts.lean) · [환원 정리와 모멘트 정의](LevinsonReduction.lean) · [Young §1, 식 (1.1)](https://arxiv.org/pdf/1002.4403#page=1)

### 다음 단계에 넘기는 타입

$L=\log X$, $M=X^\theta$, $\sigma=1/2-R/L$, $s_t=\sigma+it$, $P(y)=y$다. 모든 큰 **실수** $X$에 대해 같은 블록 매개변수로
$$
 \psi_X(s)=\sum_{1\le n\le\lfloor M\rfloor}
 \frac{\mu(n)}{n^{s+1/2-\sigma}} P\!\left(\frac{\log(M/n)}{\log M}\right),\qquad
 A_X(F)=\frac1X\int_X^{2X}|F(s_t)\psi_X(s_t)|^2\,dt
$$
를 쓴다. `main`은 $Q=1-x$에서 $A_X(\zeta+\zeta'/L)\to c$이고, `bounded`는 $Q=1$에서 어떤 $B\in\mathbb R$에 대해 결국 $A_X(\zeta)\le B$라는 조건이다. `proportion_gt_one_third_of_block_moments`는 두 필드와 $1/3<1-\log(c)/R$를 받아 엄격한 비율을 돌려준다. 두 필드를 채우는 모멘트 점근식과 수치 여유의 무조건 증명은 후속 단계의 산출물이다.

### 증명과 수량화된 오차

| 모듈 | 독립 검토 지점 |
|---|---|
| [ZeroCounts](ZeroCounts.lean) | 유한합, 양의 중복도, 반사 대칭, 단위 높이 중복도 합 $O(\log X)$, 전체 직사각형 편각 적분, 임의의 큰 $T$에서 거리 2 안의 좋은 높이. |
| [AuxiliaryCount](AuxiliaryCount.lean) | $H=s(s-1)\Gamma_{\mathbb R}(s)/2$, $\xi=H\zeta$, $G=\zeta/2+\xi'/(LH)$. 임계선에서 $\xi$는 실수이고 $\xi'$는 순허수다. 이 모듈에서 $2\pi N(T)=T\log T+O(T)$ 및 $2\pi[N(2X)-N(X)]/(X\log X)\to1$까지 증명한다. |
| [BoundaryLogs](BoundaryLogs.lean) | 검증된 `Ingham.littlewood_formula`의 일치하는 로그 가지, 겹치는 영점의 약수 가중치, 수평 Jensen 원판의 교차수와 편각 상계, 네 변 전체의 비소멸을 만족하는 절단 선택. |
| [LevinsonReduction](LevinsonReduction.lean) | $A_X(G)-A_X(V)\to0$, 고정 우변 $b=3/2$의 균등 $G\psi_X=1+o(1)$, 두 수평변을 포함하는 띠에서 다항 성장, `dyadic_count_bound` → `dyadic_levinson` → `levinson_littlewood`. |

공통 영점은 $HG$에 $i e$를 더해 처리한다. $e>0$를 각 블록에서 충분히 작게 고르면 임계선 위에서 실수부 $\xi/2$를 보존하면서 보조함수가 0을 피한다. 수직선과 높이도 미소량 $d$만큼 움직여 큰 직사각형의 경계를 비운다. 안쪽 블록은 $[X+1-d,2X-1-d]$이며 길이는 정확히 $X-2$다. 왼쪽 평균은 고정 콤팩트 구간에서 **제곱노름의 연속성**과 전체 블록 적분의 비음수성으로 제어한다. 고정 왼쪽 변에 있는 영점에서 $\log 0$의 경곗값을 주지 않아도 된다. [섭동의 임계선 계수](AuxiliaryCount.lean) · [절단 선택과 왼쪽 변 안정성](BoundaryLogs.lean)

수평 교차수·편각 오차는 $O(\log X)$다. 감마 인자와 오른쪽 수직변의 편각을 조립할 때는 $O(X)$를 허용한다. 이 증명이 인증하는 유한 블록 추정은 모든 $m>c$, $\eta>0$에 대해 어떤 $K>0$가 존재하여 모든 충분히 큰 $X$에서
$$
 (X-2)\frac{L}{2}\le(\Delta N_0+1)\pi+KX
      +\frac{L}{R}\!\left(\frac{X-2}{2}\log m+2\eta X\right)
$$
가 성립한다는 것이다. 여기서 $\Delta N_0=N_0(2X)-N_0(X)$다. 설계서에 예시한 무섭동 $N_G$의 $O(\log X)$ 유한 블록 비교식은 독립적으로 인증한 항목에서 제외한다. 위 식으로부터 원하는 임의의 $\varepsilon>0$에 대해 결국 $2\pi\Delta N_0/(XL)\ge1-\log A_X(V)/R-\varepsilon$을 얻었다. 모든 큰 상단 $T$에서 $T,T/2,T/4,\ldots$를 따라 내려가면 마지막 높이는 고정 구간 $[T_1,2T_1]$에 든다. 여기에서 남는 손실은 $O(N(2T_1))$이며, $N(T)$로 나누면 0으로 간다. [블록 부등식과 망원합](LevinsonReduction.lean)

### 검증과 재현

첫 깨끗한 빌드의 네 모듈과 공개 정리 72개가 통과했다. 각 정리의 공리는 `propext`, `Classical.choice`, `Quot.sound`이며 `nanoda_bin`은 내보낸 의존 선언 **65,293개**를 오류 없이 검사했다. `proofs.ndjson`의 SHA-256은 `cb5d71e58072daf51ce63584335341b71ba86c7595ce177342815b3c6913708a`이다. 별도 소비자 파일을 표준입력으로 컴파일하여, 위의 두 모멘트 필드와 수치 여유에서 엄격한 결론을 직접 적용할 수 있음도 확인했다. [실행 기록](stage1-verification.log) · [공리 출력](LevinsonReduction.log) · [독립 커널 로그](nanoda.log)

최종 소스를 두 차례 빈 빌드 디렉터리에서 재현했다. `replay.Evb2hy`와 `replay.5pPW7W` 모두 종료 코드 0이며, 490,011,133바이트의 증명 스트림은 `cmp`로도 일치했다. 최종 영수증 9항목의 지문이 모두 같다. [두 번째 재현 기록](stage1-replay.log)

프로젝트 루트에서 다음 명령으로 소스·캐시 해시, 네 모듈의 경고 오류 빌드, 공개 정리 공리, 증명 스트림 및 독립 커널 결과를 다시 검사할 수 있다. 스크립트는 새 `replay.XXXXXX/`를 만들고 기존 영수증과 바이트 단위로 비교한다.

```sh
sh .runs/levinson-stage1.BLDvlc/reproduce.sh
```

고정 의존성은 Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `.runs/control-storage.YYtnzr`의 Track A·Ingham 캐시다. `nanoda_bin` 설정은 허용 목록 바깥 공리를 오류로 처리한다. 소스 검사는 네 신규 모듈의 `sorry`, `admit`, `axiom`, `native_decide`를 거부한다. [재현 스크립트](reproduce.sh) · [소스·캐시 지문](SOURCE.sha256) · [검사 설정](kernel.json) · [인증 산출물 지문](RECEIPT.sha256)
