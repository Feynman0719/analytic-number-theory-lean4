# Ingham 대조 과제 5단계 · ④ 임계선 제타 함수의 4차 모멘트

절대상수 $C>0$가 존재하여 모든 실수 $T\ge2$, $0\le e\le1$에 대해
$$
\int_e^{T+e}|\zeta(1/2+it)|^4\,dt\le C T(\log T)^4.
$$
이 정리를 Lean에서 증명했다. 문헌 정리를 가설로 받은 입력은 0개다. 주 선언은 FourthMoment.lean의 `Fourth.shifted_fourth_moment`이다.

## 문헌과 적용 범위

- Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2판 §7.6, 식 (7.6.2)는 Ingham의 원점 기준 4차 모멘트에 주항 $T\log^4T/(2\pi^2)$와 오차 $O(T\log^3T)$를 준다. 이번 목표는 동일한 로그 지수의 상계다. [교과서 사본, PDF 79쪽](../control-survey.Ijp45m/Titchmarsh.pdf#page=79) · [Ingham 원논문](https://doi.org/10.1112/plms/s2-27.1.273)
- Chourasiya–Simonič의 Corollary 2, 식 (8)은 $T\ge3000$에서 $\mathcal M_2(T)\le\pi^{-2}T\log^4(T/2)+20.7225T\log^{7/2}(T/2)+1.9532\cdot10^6$을 준다. 이 책과 논문의 명제는 해석적 증거로 대조했다. Lean 증명은 고정된 라이브러리와 이번 실행의 보조정리로 로그 네제곱 상계를 도출한다. 주항, 수치상수와 오차항의 재현은 이번 정리의 범위 밖이다. [원문 식 (7)–(9)](https://arxiv.org/html/2507.15184v1#S1)
- ②의 결론은 $T\ge2$를 고정한 뒤 충분히 작은 양의 $e$에서 성립한다. 여기서는 $C$를 먼저 고른 뒤 $0\le e\le1$ 전부를 덮는다. 증명 마지막에 정수 $N=\lceil T+1\rceil\le2T$를 써서 $[e,T+e]\subset[0,N]$을 적용한다. ④의 $N$은 증명 내부의 절단점이다. ③의 $K=X+1$은 이 $N$과 독립이다.
- ③의 `Ingham.rectangle_means`에서 실제 $M_K$의 평균제곱을 가져왔다. $K\ge2$인 정수에 대해 절대상수 $A,B>0$를 먼저 정하면 위와 같은 높이에서
$$
\int_e^{T+e}|(\zeta M_K-1)(1/2+it)|^{4/3}\,dt
\le4\left[(AT\log^4 T)^{1/3}\{B(T+K)\log K\}^{2/3}+T\right].
$$
  Hölder 지수 $3$과 $3/2$를 쓰면 각각 제타의 4차와 $M_K$의 2차가 나타난다. 이는 후속 보간에 들어가는 임계선 입력이다. $K$를 $T$와 같은 차수로 고르면 위 식의 우변은 $O(T\log^2T)$다. 오른쪽 선의 입력은 ③에서 이미 증명했다. [Chourasiya–Simonič §4, Lemma 9의 증명](https://arxiv.org/html/2507.15184v1#S4)

## 상계의 유도

$d(n)$을 양의 약수 개수, $P_N(s)=\sum_{n\le N}d(n)n^{-s}$, $E_N(s)=\zeta(s)^2-P_N(s)$, $B_N=\exp(1)(2+\log N)^4$로 둔다.

1. $d(ab)\le d(a)d(b)$에서 $d(n)^2\le(d*d)(n)$를 얻는다. 양의 실수 $u>1$에서 이 네 겹 디리클레 급수와 $\zeta(u)\le1+1/(u-1)$를 결합한다. $u=1+(1+\log N)^{-1}$이면 $N^{u-1}\le\exp(1)$이므로
$$
\sum_{n\le N}d(n)^2/n\le B_N,\qquad N\sum_{N<n\le J}d(n)^2/n^2\le B_N
$$
가 모든 $J$에서 성립한다. ③의 유한 디리클레 다항식 평균값 부등식과 가중 평균값 부등식에 각각 적용하고, 절대수렴과 지배수렴으로 실제 나머지에 전달한다. 결과는
$$
\int_1^{2N}|P_N(1/2+it)|^2dt\ll NB_N,\qquad
N\int_1^{2N}|E_N(3/2+it)|^2dt\ll B_N.
$$

2. $q(s)=\Gamma_{\mathbb R}(s)/\Gamma_{\mathbb R}(1-s)$라 두면 함수방정식에 의해 임계선에서 $|q|=1$, $q\zeta^2=|\zeta|^2$다. 실수 $a$와 복소수 $p$에 대한 $a^2\le2\Re((a-p)^2)+2|p|^2$에 $a=|\zeta|^2$, $p=qP_N$을 대입한다. 부호가 있는 $\Re((qE_N)^2)$를 이 단계에서 보존해야 경로를 옮길 수 있다.

3. 직사각형 $[1/2,3/2]+i[1,2N]$에서 $F_N(s)=W_N(s)(q(s)E_N(s))^2$에 코시 정리를 적용한다. 여기서
$$
W_N(s)=\{1+\exp[-i(s-1/2)-N]\}^{-32}.
$$
임계선에서 $W_N$은 양의 실수이고 $1\le t\le N$이면 $W_N\ge2^{-32}$다. 직사각형 안에서는 $|W_N|\le1$. 위쪽 변에서는 $(\cos 1)^{-32}e^{-32N}$가 감마 인자와 제타 함수의 조잡한 성장 상계에 나타나는 $e^{24N}$를 상쇄한다. 아래쪽 변의 높이는 1이어서 극을 지나지 않는다. 오른쪽 변에서 감마 재귀식은 $|q(s)|=|1-s|/(2\pi)$를 준다. 따라서 오른쪽 변은 $O(N^2)\int_1^{2N}|E_N(3/2+it)|^2dt=O(NB_N)$이고, 수평 두 변도 $O(NB_N)$이다. 2의 부등식을 적분하고 $[0,1]$ 적분을 연속성으로 흡수하여 결론을 얻는다.

## 검증과 재사용

- Lean 4.36.0 (611c117b), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. ②의 GrowthInput과 ③의 SharpMean 및 그 의존성을 고정 빌드에서 읽었다.
- 수학 모듈 9개의 선언은 64개다. 공개 정리 29개, 내부 정리 20개, 공개 정의 11개, 내부 정의 4개다. 이 중 `gamma_major`의 증명은 PNT+의 `norm_Gamma_le_Gamma_re`에서 가져왔고, `tau_submul`은 Salt와 같은 Mathlib의 `Nat.divisors_mul`과 `Finset.card_mul_le`를 사용한다. 명제 대조용 증명 2개는 별도 집계다. [PNT+ 감마 적분 보조정리](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/Backlund/ZeroCountCrude.lean#L278) · [Salt 약수 개수 상계](https://github.com/jyh/salt/blob/9a14110f9fdfc7427f93284203aca1582b00e12a/Salt/MR/SPartCore.lean)
- `StatementCheck.lean`은 ②의 양의 이동 필터와 복소수 좌표, ③의 정수 $K$ 및 유한합 $\sum_{n\le K}\mu(n)/n^s$로 진술을 다시 작성해 증명했다. `semantic/Types.lean`은 공개 정리의 타입을 분리해 컴파일한 기록이다. 이 파일의 타입 검사 전용 sorry는 증명 내보내기에 포함되지 않는다. 조항별 대조를 마쳤으며 독립 인간 심사 상태는 pending이다.
- 회차 중 해결한 장애는 **Mathlib 공백**이었다. 고정 소스에서 바로 적용할 4차 모멘트 선언을 찾지 못해 약수 계수의 평균값, 정확한 감마 비와 가중 경계 적분을 연결했다. 최종 ④에서 막힌 보조정리는 0개다. 전체 Ingham 추정에는 ⑤ Gabriel 보간과 ⑥ 끝점 추정·균등 재합산이 남았다.
- 같은 워크스페이스에서 `sh replay.sh`는 새 로컬 실행 폴더에 소스만 복사한다. 엄격 빌드, 공리 검사, 내보내기, nanoda 및 해시 대조를 처음부터 실행한다. 완료 실행의 개별 공리 및 타입은 axioms.log와 compile.log, 커널 결과는 kernel.log, 내보내기 대조는 receipt-check.log에 있다.

엄격 빌드와 nanoda 모두 종료 코드 0. 수학 모듈 64개와 대조용 2개를 합친 66개 모두에서 정확히 propext, Classical.choice, Quot.sound가 출력됐고, 같은 이름을 내보내기에서 다시 확인했다. 독립 커널이 검사한 전이 의존성 포함 선언은 61,650개다. 압축 해제 스트림과 소스 체크섬 일치를 확인했다. 소요 시간은 2026-11-29 13:46:47–14:04:08 KST, 17분 21초.
