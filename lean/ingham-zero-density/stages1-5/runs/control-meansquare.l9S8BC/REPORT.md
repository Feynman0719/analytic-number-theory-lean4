# Ingham 대조 과제 4단계 · ③ 평균제곱

②에서 사용한 정수 절단점은 $K=X+1$이다. $M_K(s)=\sum_{1\le n\le K}\mu(n)n^{-s}$, $f_K(s)=\zeta(s) M_K(s)-1$로 둔다. $h_K(s)=1-f_K(s)^2$는 ②의 검출함수와 모든 $s$에서 같다.

정수 $K\ge2$, 길이 $T\ge0$, 임의의 실수 이동량 $e$, 고정 $\delta>0$에 대해 다음을 증명했다.

$$
\int_e^{T+e}|M_K(1/2+it)|^2\,dt\ll(T+K)\log K,\qquad
\int_e^{T+e}|f_K(1+\delta/\log K+it)|^2\,dt\ll_\delta(1+T/K)(\log K)^2.
$$

첫 상수는 절대상수다. 둘째 상수는 $K,T,e$에 균등하다. Lean의 결합 정리에서 $\delta$를 먼저 고정하며 첫 상수의 독립성은 별도 정리 `mollifier_mean`과 결합 정리의 증명에 들어 있다. ②에서 요구하는 $T\ge2$와 충분히 작은 양의 $e$가 모두 포함된다. 부등식에는 $e$에 대한 극한이나 $T$에서의 영점 배제 가설이 없다. $K=1$에서는 $\delta/\log K$를 쓰지 않고 아래의 일반 $\eta>0$ 추정만 사용한다.

## 문헌과 명제의 대조

| 원문과 적용 조건 | 이 실행의 결론 |
|---|---|
| Chourasiya–Simonič §4, 식 (29), Lemma 5. $X\ge X_0\ge10^9$, $T>0$. $[0,T]$에서 $(C_1(X_0)T+C_2(X_0)X)\log X$. | 원문의 $X$를 정수 $K$에 적용했다. 양화 순서와 함수 정의를 별도 파일에서 검증했다. 절대상수를 사용하여 같은 $T,K,\log K$ 차수를 얻었다. |
| 같은 절 Lemma 6. 위 조건과 $\delta>0$. $[0,T]$에서 $(C_3(X_0,\delta)+C_4(X_0,\delta)(T+\pi m_0)/X)\log^2 X$. | $F_X(1+\delta/\log X,0,T,1/2)$의 적분 지수는 2다. 이동 구간의 길이만으로 같은 차수를 증명했다. 원문의 수치상수 및 $\delta$에 대한 정밀한 최적화는 재현 범위 밖이다. |
| ②의 왼쪽 수직변은 $\Re s=a-e$이고 오른쪽 변은 4다. | 여기서 $1/2$와 $1+\delta/\log K$는 후속 보간의 입력 수직선이다. 왼쪽 변의 로그 적분 추정에는 ④–⑥이 필요하다. |

[Chourasiya–Simonič, §4, Lemmata 5–6](https://arxiv.org/html/2507.15184v1#S4) · [Kadiri–Lumley–Ng, Lemmata 4.1, 4.3](https://www.cs.uleth.ca/~kadiri/articles/Explicit-zero-density-for-the-Riemann-zeta-function-JMAA-May2018.pdf)

## 증명의 핵심

1. 유한 지수합에 대해 Expdb의 분리 주파수 평균값 정리를 $-\log n/(2\pi)$에 적용하고 $\sum_{n\le K}\mu(n)^2/n\le1+\log K$를 써서 임계선 $M_K$를 처리했다.
2. 무한급수에는 주파수마다 다른 가중치가 필요하다. `weighted_mean`은 Plancherel 항등식과 평활함수의 지지에서 겹치는 정수 주파수의 개수를 사용하여 $\int_H^V|\sum a_n n^{-it}|^2\,dt\ll\sum(V-H+n)|a_n|^2$를 준다. 모든 유한 다항식과 모든 $H\le V$에 균등하다.
3. $f_K$의 계수는 $n\le K$에서 0, $n>K$에서 $\lambda_K(n)=\sum_{d\mid n,\ d\le K}\mu(d)$다. $u>1$과 모든 유한집합 $S$에서 $\sum_{n\in S}\lambda_K(n)^2 n^{-u}\le4(1+1/(u-1))(1+\log K)$를 증명했다. 최소공배수 이차합을 Jordan 함수로 대각화하고 $u\ge1$에서 $|\sum_{d\le N,(d,g)=1}\mu(d)d^{-u}|\le2$를 사용했다. 이 균등성이 로그 한 개의 손실을 막는다.
4. $u=1+2\eta$, $n>K$에서 $(V-H+n)n^{-2(1+\eta)}\le(1+(V-H)/K)n^{-u}$. 모든 유한 부분합의 적분을 제한한 뒤 절대수렴과 지배수렴으로 실제 $f_K$에 전달했다. 따라서 일반 $\eta>0$에서 $(1+(V-H)/K)(1+1/(2\eta))(1+\log K)$의 절대상수배를 얻었다. $\eta=\delta/\log K$와 $V-H=T$를 대입하면 두 번째 목표가 나온다.

중간에 이진 구간으로 자른 급수를 직접 추정한 `remainder_mean`도 검증했다. $\eta=\delta/\log K$에서 이 경로만으로는 로그 네제곱이 남는다. 최종 결과는 계수 상쇄를 쓰는 `remainder_mean_sharp`를 사용한다.

## 증거와 집계

- Lean 4.36.0 (611c117b), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. ②의 Mollifier 및 그 전이 의존성은 동일 워크스페이스의 고정 빌드에서 읽었다.
- 이번 수학 모듈에서 작성·적응한 선언은 50개다. 공개 정리 15개, 내부 정리 22개, 공개 정의 7개, 내부 정의 6개다. 이 가운데 내부 Fourier 항등식 하나는 Expdb의 증명을 적응했다. 별도 명제 대조용 선언 3개와 이미 존재하는 Salt의 급수 보조정리 1개, Expdb 3개 모듈은 이 수에서 제외했다. 미형식화 입력은 0개다.
- Expdb에서 Basic/Definitions, Fourier/Bump, Fourier/L2Integral을 포팅했다. Bump와 L2Integral에서 이름이 바뀐 보조정리와 인스턴스 표기를 고쳤다. Salt에서 급수의 적분 비교 보조정리를 재사용했다. 원 라이선스는 LICENSE-Apache-2.0에 있다. [Expdb의 Fourier 추정](https://github.com/teorth/expdb/blob/e5010ca118ad2402771327354fff9ffb4c1e4d74/Expdb/Fourier/L2Integral.lean) · [Salt의 급수 보조정리](https://github.com/jyh/salt/blob/9a14110f9fdfc7427f93284203aca1582b00e12a/Salt/SW/MobiusRateClose.lean)
- `semantic/Certificate.lean`은 정수 $K$와 유한합 $\sum\mu(n)/n^s$를 직접 적고 실제 $\zeta M_K-1$로 두 상계를 다시 증명한다. 공개 명제를 별도로 추출한 `semantic/Types.lean`의 sorry는 타입 검사에만 사용한다. 커널 내보내기는 증명이 있는 Certificate와 연구 모듈만 가져온다. 정의, 지수, 양화 순서, 범위와 상수에 대한 조항 대조를 마쳤다. 독립 인간 심사는 pending이다.
- 장애 분류는 Mathlib 공백이다. 고정 환경에서 이번 증명에 필요한 계수별 가중 평균값 부등식과 절단 뫼비우스 계수 제곱합을 직접 형식화해 해결했다. ③에 남은 보조정리는 없다. Ingham 전체에는 ④ 임계선 제타 4차 모멘트, ⑤ Gabriel 보간, ⑥ 끝점 추정 및 균등 재합산이 남았다.
- 공개 저장소 루트에서 Mathlib 캐시를 받은 뒤 `python3 scripts/verify_all.py ingham`을 실행한다. 이 명령은 해당 Lean 소스와 의존 대상을 빌드하고 대표 선언의 공리를 검사한다. 이 보고서의 독립 커널 수치와 영수증은 당시 로컬 실행 기록이다.

최종 엄격 빌드와 nanoda의 종료 코드는 모두 0이다. nanoda는 의존성 포함 62,549개 선언을 오류 없이 검사했다. 집계 대상 50개, 감사용 3개, Salt 보조정리 1개를 더한 54개 선언 각각에서 정확히 propext, Classical.choice, Quot.sound 세 공리가 출력되었다. 54개 선언을 커널에 보낸 내보내기에서 이름으로 다시 확인하고, 압축 해제한 증명과 소스의 SHA-256을 대조했다. 개별 결과는 receipt-check.log, source-check.log, kernel.log에 있다. 검증 종료는 2026-11-29 13:38:57 KST이다. 13:13:14부터 25분 43초가 소요되었다.
