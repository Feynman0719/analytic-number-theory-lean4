# Ingham 대조 과제 6단계 · ⑤ Gabriel 보간

③의 오른쪽 선 평균제곱과 ④의 임계선 \(4/3\)차 모멘트로부터 실제 뫼비우스 다항식의 중간선 모멘트를 증명했다. ②의 Littlewood 계수식에 대입한 결과는 [Stage6Check.lean](Stage6Check.lean)의 `rectangle_count`이다. 문헌 정리를 미형식화 가설로 받은 수는 0개다.

## 정리와 적용 범위

\(K=X+1\ge2\)는 정수, \(M_K(s)=\sum_{n\le K}\mu(n)n^{-s}\), \(f_K=\zeta M_K-1\), \(h_K=1-f_K^2\)이다. \(\delta>0\)를 정하고 \(\beta=1+\delta/\log K\le3/2\), \(1/2\le x\le\beta\), \(T\ge2,\ 0<e\le1\)을 취한다. \(V=T+2\)로 두고 다음 값을 쓴다.

\[
\begin{aligned}
\theta&=(x-1/2)/(\beta-1/2), & p&=4/(3-\theta),\\
u&=3(1-\theta)/(3-\theta), &v&=2\theta/(3-\theta),\\
L&=2\cdot3^8\cdot4\left[(AV(1+\log V)^4)^{1/3}
          (B(V+K)\log K)^{2/3}+V\right],&
R&=C(1+T/K)(\log K)^2 .
\end{aligned}
\]

③, ④에서 오는 \(A,B>0\)는 절대상수이고 \(C>0\)는 \(\delta\)에 의존할 수 있다. 결합한 Lean 정리는 \(\forall\delta>0\,\exists A,B,C>0\,\forall K,T,e,x\) 순서다. \(\delta\)와 무관한 왼쪽 상수의 선택은 [Endpoint.lean](Endpoint.lean)의 `left_window`에서 따로 확인한다. 다음 두 부등식을 증명했다.

\[
\begin{aligned}
\int_e^{T+e}|f_K(x+it)|^p\,dt
 &\le \left(3^6\frac{|x+ie|}{|x-1+ie|}\right)^p L^uR^v,\\
\int_e^{T+e}\log |h_K(x+it)|\,dt
 &\le 2+3(2\cdot3^6)^p L^uR^v .
\end{aligned}
\]

두 번째 상계는 \(e\)에 균등하다. \(x\)가 \(e\)에 의존하면 \(p,u,v\)는 그 \(x\)에서 평가한다. 첫 번째 상계에서 \(x=1\)이면 하단의 극 보정이 커진다. 두 번째 상계를 쓰면 ②의 왼쪽 적분에 이 손실이 전달되지 않는다.

## 문헌 대조와 증명

| 항목 | 문헌 | 이번 Lean 명제 |
|---|---|---|
| 보간 원리 | Gabriel (1927), Theorem 2를 재진술한 Lemma 3 식 (19)–(21)은 전 실수선 적분과 양의 역수 지수를 사용한다. | `finite_interval`은 오른쪽 반평면에서 정칙이고 닫힌 띠에서 유계인 함수에 대해, 유한 구간의 *모든 허수 평행이동*에 성립하는 양 끝선 \(L^p\) 노름 상계를 보간한다. 증명 범위는 두 끝 차수 모두 \(1<p_i<\infty\)이며 이번 \(4/3,2\)를 포함한다. |
| 지수 | §4 Lemma 9에서 \(\lambda=3/4,\ \mu=1/2\), 오른쪽 선은 \(1+\delta/\log K\)다. | \(1/p=(1-\theta)3/4+\theta/2\), \(u+v=1\). \(\theta=0\)이면 \((p,u,v)=(4/3,1,0)\), \(\theta=1\)이면 \((2,0,1)\)이다. |
| 아래 높이 | 정리 4 식 (23)은 \(x=1\)이고 극이 있으면 \(H>0\)을 요구한다. 따름정리 6 식 (30)과 Lemma 9는 \(H>1\)을 사용한다. | \(H=e,\ T_{\rm upper}=T+e\)로 둔다. 식 (23)의 1차 극 보정 \(|x+ie|/|x-1+ie|\)를 유지한다. 논문의 가우스 가중 명시상수 대신 유리함수 가중에서 얻은 상수를 사용한다. |
| ②의 왼쪽 변 | 오른쪽 보간선과 Littlewood 직사각형의 오른쪽 변은 다르다. | \(1/2<a\le\sigma\le1\)이면 충분히 작은 모든 \(e>0\)에서 \(x=a-e\ge1/2\)이다. ②의 오른쪽 변은 4이고 ③의 보간선은 \(\beta\)다. \(a=1/2\)이면 \(a-e\)가 보간 띠를 벗어난다. |

출처는 [Chourasiya–Simonič, §3 Lemma 3, Theorem 4, Corollary 6](https://arxiv.org/html/2507.15184v1#S3) 및 [같은 논문 §4 Lemma 9](https://arxiv.org/html/2507.15184v1#S4)이다. Lemma 9의 명시 수치상수와 최종 지수 정리는 이번 증명 범위 밖이다.

1. `family_diff`, `pair_bound`, `finite_interval`에서 해석적 적분족에 Mathlib의 Hadamard 세 선 정리를 적용했다. 끝선에서는 Hölder를 쓰고, 목표선에서는 \(\overline{F}/(|F|+\varepsilon)\)를 써서 영점에서도 정의한 뒤 지배수렴으로 \(\varepsilon\downarrow0\)을 취했다.
2. \(s\ne1\)에서 \(F(s)=\frac{s-1}{s}(\frac V{V+s})^6f_K(s)\)를 사용했다. 실제 정의는 극을 없앤 전해석 함수 \(\zeta_1\)를 써서 \(s=1\)에서도 정칙인 값을 준다. \(\Re s\ge1/2\)에서는 \(|s-1|\le|s|\)이다.
3. 오른쪽 입력은 ③의 모든 시작 높이에 대한 평균제곱으로 평행이동을 직접 덮는다. 왼쪽은 허수 이동 \(y\)에 대해 \(S=V+|y|\), \(r=S/V\)로 두었다. ④를 \([0,S]\)에 적용하고 켤레대칭으로 \([-S,S]\)를 덮으면 입력 상계는 최대 \(r^8\) 배로 증가한다. 실제 적분 구간에서 \(V/|V+s|\le3/r\)이므로 여섯제곱 가중을 \(4/3\)차로 올릴 때 증가분이 상쇄된다.
4. 원래 함수로 돌아갈 때 \(|s|/|s-1|\)는 \(t\ge e\)에서 하단 \(e\)의 값 이하이다. 검출함수의 로그에는 \(1\le p\le2\)에서 \(\log(1+y^2)\le3y^p\)를 사용했다. 작은 높이의 추가 비용은 \(2\int_e^{T+e}\max(0,-\log t)\,dt\le2\)이다. 로그 자체의 구간 적분 가능성은 실변수 유리형 함수의 로그 적분 정리로 별도 증명했다.
5. `Stage6Check.paper_moment`는 \(K\)를 직접 양화하고 원문의 유한합과 세 실수 지수를 펼쳐 같은 상계를 인증한다. `Stage6Check.rectangle_count`는 이전 회차의 `Ingham.ingham_left_integral`과 새 로그 상계를 합성해 동일한 \(N(\sigma,T)\), 동일한 \(e\), 동일한 절단점의 부등식을 준다.

## 측정과 재현

새 소스 12개 모듈의 이름 있는 선언 66개는 정리 48개와 정의 18개로 구성된다. 구체적인 식과 심사용 원문은 [Stage6Check.lean](Stage6Check.lean), 전체 목록은 [declarations.tsv](declarations.tsv), 원문과 명제의 대조 항목은 [semantic/audit.jsonl](semantic/audit.jsonl)에 있다. 명제만 추출한 5개 검사용 초안은 별도 경로에서만 점검한다. [replay.sh](replay.sh)를 실행하면 새 로컬 실행 폴더에 빌드와 독립 커널 검증을 재현한다.

⑤에서 남은 보조정리는 0개다. 회차 중 해결한 장애는 **Mathlib 공백**이었다. 고정 버전의 스칼라 세 선 정리로부터 서로 다른 두 적분 차수의 보간을 증명하고, 하단이 0으로 가는 구간에 적용할 추정을 추가했다. 전체 대조 과제에는 **⑥**이 남았다. \(K\)와 \(a\)를 정하고 변위 극한을 취한 뒤, 임계선 근방의 끝점과 나머지 범위를 묶어 \(\sigma,T\)에 균등한 Ingham 상계를 도출해야 한다.


Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842에서 전체 엄격 재빌드와 검증 스크립트가 종료 코드 0을 냈다. 각 선언 66개의 공리 집합은 모두 propext, Classical.choice, Quot.sound였다. nanoda가 내보낸 의존성 포함 66,901개 선언을 오류 없이 검사했다. 내보내기 안에서 새 선언 66개의 이름을 각각 대조하고 SHA-256을 재확인했다. 다섯 핵심 명제의 양화사, 범위, 지수와 절단점을 대조했고 직접 표현과 기존 계수식으로의 합성을 Lean에서 확인했다. 명제 대조는 이번 회차의 감사 판정이다.

작업 시간은 14:05:38–14:25:15 KST, 19분 37초다. [공리](axioms.log) · [nanoda](kernel.log) · [이름·해시 검증](receipt-check.log) · [컴파일](compile.log)
