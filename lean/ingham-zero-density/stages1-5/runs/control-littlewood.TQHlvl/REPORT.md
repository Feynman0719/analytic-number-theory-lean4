# Ingham 대조 과제 3단계 · 직사각형 Littlewood 공식

②의 일반 항등식과 실제 Ingham 보조함수의 세 경계항을 증명했다. 주 결과는 RightEdge.lean의 `Ingham.ingham_left_integral`이다. ①의 계수로 돌아간 뒤 추정해야 하는 적분은 왼쪽 수직변에 하나 남는다. 전체 Ingham 밀도 부등식은 부분 성공이다.

## 증명한 명제

문헌의 정수 절단점을 $K=X+1\ge1$로 표기한다. $M_K(s)=\sum_{n\le K}\mu(n)n^{-s}$, $h_K=(2-\zeta M_K)\zeta M_K$이다. 코드의 `mollifier X`는 상수항 1과 $n=2,\ldots,X+1$ 항의 합이다. $N(\sigma,T)$는 $\zeta(\rho)=0$, $\Re\rho\ge\sigma$, $0<\Im\rho\le T$인 점을 해석적 소멸차수만큼 센다. 임의의 $X\in\mathbb N$, 실수 $1/2\le a\le\sigma\le1$, $T\ge2$에 대해 충분히 작은 모든 $e>0$에서 $A=a-e$, $V=T+e$라 두면

$$
2\pi(\sigma-A)N(\sigma,T)
\le \int_e^V \log|h_K(A+it)|\,dt
+1+\frac{2}{\log2}
+\pi(4-A)\left(3+\frac{2\log(100(10+V)^6K^2)}{\log(30/29)}\right).
$$

$e$의 상한은 매개변수에 의존할 수 있다. 우변의 오차 상수는 $X,a,\sigma,T,e$에 균등하다. 특히 $0<e<1/8$로 줄이면 세 변의 합산 오차는 $O(1+\log(T+2)+\log K)$다. 수직변의 높이는 $[e,T+e]$지만 좌변은 원래 높이 $T$에서의 계수이다. $a=\sigma$에서도 정리는 성립하고, 고정된 양의 간격으로 나누어 밀도를 제한할 때는 $a<\sigma$를 택한다. 적분에 직접 $e=0$을 대입한 극한 정리는 증명 범위 밖이다.

| 조항 | Lean에서 확인한 내용 |
|---|---|
| 일반 Littlewood 항등식 | `littlewood_formula`는 아랫변 높이가 양수이고 닫힌 직사각형 근방에서 해석적이며 차수가 유한하고 경계에 영점이 없는 함수에 적용된다. $2\pi\sum (\beta-A)m$은 왼쪽 로그 적분에서 오른쪽 로그 적분을 빼고, 위 편각 적분을 더하고, 아래 편각 적분을 뺀 값이다. 두 수평변의 로그는 오른변에서 연속으로 이어진다. |
| PNT+의 범위 | `rectangleIntegral_logDeriv_eq_sum_meromorphicOrderAt`은 무가중 부호 있는 약수를 센다. `rectangle_argumentChange_eq_two_pi_sum_meromorphicOrderAt`은 편각 변화와 정규화된 적분의 관계를 명시적으로 가정한다. 이 연구에서는 단순극 유수 정리를 $(s-q)f'/f$에 적용했고, 변별 로그의 존재와 부분적분을 증명했다. |
| ①과의 일치 | `detector_order`는 추가 영점이나 중복 영점이 있어도 $m_{h_K}(\rho)\ge m_\zeta(\rho)$임을 보인다. `detector_count`는 원문의 식 (32)를 분모로 나누기 전의 형태로 준다. 높이 차이는 $H<\Im\rho\le T$이다. `ingham_rectangle`는 작은 양의 이동으로 $N(\sigma,e)=0$, $N(\sigma,T+e)=N(\sigma,T)$를 써서 모든 $T\ge2$에 적용한다. $\Re\rho=\sigma$, $\Im\rho=T$ 영점과 그 중복도가 모두 포함된다. |
| 수평변 | $\Re h_K(4+it)\ge1/2$. 수평변에서 $\Re h_K$의 영점을 포함하는 유한집합의 크기를 반사함수와 Jensen 공식으로 제한한다. 반사함수의 (정칙화한) 바깥 반지름은 $15/4$, 안쪽 반지름은 $29/8$이다. $s=1$의 극을 먼저 제거해 $e\downarrow0$에서도 같은 추정을 쓴다. |
| 오른쪽 수직변 | $\Re s\ge4$에서 $\lVert \log h_K(s)\rVert\le2^{-(\Re s-4)}$. Cauchy–Goursat로 오른쪽으로 옮겨 모든 실수 $H\le V$에서 $\lvert \int_H^V\log\rverth_K(4+it)\lvert dt\rvert\le 1+2/\log2$를 얻었다. |
| ζ 자체 | `zeta_littlewood`는 ①의 각 영점과 중복도에 대한 등식이다. `zeta_littlewood_error`는 수평 오차를 $2\pi(2\log(20(6+T)^3)/\log(14/13)+3)$으로 제한한다. `weight_shift`는 왼쪽 변을 $\sigma-e$로 옮기면 가중합이 정확히 $eN(\sigma,T)$만큼 증가함을 증명한다. |

문헌 대조는 Titchmarsh 2판 §9.9의 Littlewood 공식과 Chourasiya–Simonič §4 식 (32)를 기준으로 했다. 오른변을 4로 고정하고, 극을 피하는 이동 직사각형을 사용하고, 오른변 상계를 직접 증명했다. 원문의 수치 상수를 재현하는 작업은 포함하지 않았다. [원문 식 (32)](https://arxiv.org/html/2507.15184v1#S4)

## 환경과 증거

Lean 4.36.0 (611c117b), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. ① ZeroCount.lean은 2단계 파일과 동일하다. PNT+의 고정 커밋 471f10c8164d59ed782680c5cd5d884e632e43c9에서 4개 모듈을 로컬 재컴파일했다. prepare.py에는 Architect·blueprint 메타데이터 대체와 제거, 두 private 정리의 접근성 변경, Real.arctan 이름 한정이 기록되어 있다. GrowthInput.lean은 Yu의 고정 커밋 4c38d98acbd1d02eff23f3f7081627e5316b3d64에서 정칙화 ζ의 Mellin 공식과 나머지 상계 증명을 가져왔다. [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/RectangleArgumentPrinciple.lean) · [Mellin 증명](https://github.com/YinkaiYu/zeta-zero-free-lean/blob/4c38d98acbd1d02eff23f3f7081627e5316b3d64/Solution.lean)

새 선언은 공개 정리 26개, 내부 증명 22개, 정의 9개(공개 5개와 내부 4개)로 총 57개다. ①과 외부 모듈에서 재사용한 선언은 집계에서 제외했다. 미형식화 입력은 0개다. 수학적 가정은 일반 정리의 타입에 표시되고 실제 ζ와 $h_K$에 대한 최종 정리에서 해당 조건들을 증명했다. semantic/checks.log는 7개 주요 정리의 정교화된 타입을 기록한다. semantic/Types.lean의 명제 단독 검사용 sorry는 검증 모듈들과 별도로 컴파일했다. 수동 조항 대조를 마쳤고 독립 인간 심사는 pending이다.

③ 뫼비우스 다항식과 관련 함수의 평균제곱, ④ 임계선 ζ의 4차 모멘트 상계, ⑤ Gabriel 보간, ⑥ 균등 재합산 및 끝점 추정이 남았다. 이번 회차에서 수정한 장애 분류는 Lean 기술 문제(편각 가지 연결, 차수의 형 변환, 적분 경로와 끝점 정규화)이다. 고정 환경에서 직접 채운 부분은 가중 직사각형 항등식과 해당 검출함수용 경계 추정이었다. ③–⑥은 미착수다.

같은 워크스페이스에서 이 폴더의 replay.sh를 sh로 실행하면 새 로컬 .runs/control-littlewood-replay.*에 빌드·공리·커널 검사를 재현한다. 완성 증명과 체크섬은 SHA256SUMS, export.sha256, kernel.json, kernel.log 및 proofs.ndjson.gz에 보관한다.

최종 검증은 성공했다. 경고를 오류로 처리한 전체 재빌드 종료, 공개 정리 26개 각각에 propext, Classical.choice, Quot.sound만 검출. nanoda는 공동 의존성 폐포 64,759개 선언을 오류 없이 검사했다. 압축 해제한 증명 내보내기와 소스 파일의 SHA-256을 다시 대조했다. 작업 시간은 12:42:47–13:10:46 KST, 27분 59초다.
