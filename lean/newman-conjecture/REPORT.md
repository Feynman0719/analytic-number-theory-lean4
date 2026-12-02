# 음의 시간마다 존재하는 de Bruijn–Newman 함수의 비실근

모든 실수 ε>0, R>0에 대해 실제 적분 함수 H(−ε,·)는 반경 R 밖에 비실근을 갖는다. 이 명제를 `Newman.infinitely_many_nonreal_zeros`로, 비실근 집합의 무한성을 `Newman.nonreal_zero_set_infinite`로 증명했다. 실근만 갖는 시간 집합의 하한에 관한 결론은 `Newman.newman_conjecture`다. [최종 선언](NewmanMain.lean)

## 착수 대조

1. 앞 실행에서 조사한 일곱 고정 Git 트리와 그 기록의 해시를 확인하고 재사용했다. 리비전과 경로 일치 목록은 [조사 로그](survey.log)에 있다.
2. Mathlib, PNT+, Salt, FormalConjectures, LeanEval에서는 해당 검색어와 일치한 Lean 경로가 없었다. smccolm의 Rodgers–Tao 전용 경로에는 조사 시점에 `.gitkeep`만 있었다. [조사 스크립트](survey.py)
3. openai/math를 포함한 조사 범위에서 같은 최종 선언은 식별되지 않았다. 경로명 조사는 다른 이름으로 작성된 파일 내부까지 판정할 수 없다. 일곱 저장소 밖의 비교 범위는 [선행 대조](../newman-ge-zero-GBfQ5d/REPORT.md)에 기록했다.
4. Rodgers–Tao 정리 1은 표준 H에 대한 Λ≥0이다. 모든 음의 시간에 무한히 많은 비실근이 있다는 강한 형태와 가중 Dirichlet 급수의 연결은 Dobner가 제시했다. [Rodgers–Tao](https://arxiv.org/abs/1801.05914) · [Dobner](https://arxiv.org/abs/2005.05142)
5. 이 실행의 기여는 제타 연결부터 강한 결론까지의 Lean 증명과 독립 커널 검사다. 입력은 고정 Mathlib과 로컬에서 작성한 증명 소스다. 문헌 정리를 가정하는 매개변수는 최종 선언에 없다.

## 함수와 양화사

`Phi`의 합은 자연수 전체를 돌며 0번 모드가 항상 0이다. 정의된 H는 양의 반직선에서 주어진 Φ에 가우스 인자와 복소 코사인을 곱한 적분이다. `xi`는 Mathlib의 정칙화된 완성 제타로 정의했다. 0, 1 이외에서 표준 완성 제타와의 곱셈식이 성립하고, Re s>1에서는 실제 `riemannZeta`와 연결된다. `Newman.heat_xi`는 모든 ε>0, s∈ℂ에 대해 다음 항등식을 제공한다. [정의](NewmanDef.lean) · [열변형 항등식](TimeZero.lean)

$$8H(-\varepsilon,-2i(s-1/2))=X_\varepsilon(s).$$

`realZeroTimes`는 모든 복소 영점의 허수부가 0인 실수 시간들의 집합이고 `newmanConstant`는 그 실수 하한이다. `realZeroTimes_nonnegative`가 그 집합의 각 원소가 0 이상임을 보인다. `threshold_nonnegative`는 임의의 실수 Λ에 대해 Λ를 넘는 모든 시간이 이 집합에 속하면 Λ≥0임을 준다. 고전적 반직선 특성화 자체와 상계 Λ≤1/2는 여기서 증명한 정리의 범위 밖이다. 이 구분은 특히 실수형 `sInf`의 빈 집합 규약과 무관하게 하한의 의미를 확인하게 해 준다. [상수와 하한](NewmanMain.lean)

## 증명이 닫히는 지점

출발 자료 §5에서 얻은 수직 가우스 평균과 감마 로그미분을 사용했다. 이전 실행이 남긴 (14)의 전영역 상대오차와 (15)–(19)의 등고선·시험함수 연쇄는 개별적으로 형식화하지 않았다. 이번 증명은 고정 수직선에서 이동한 함수들의 국소 균등극한으로 최종 명제를 도출한다. [출발 손증명](../rdeep-chain-weil-flow-tagxOA/REPORT.md) · [이전 실행](../newman-ge-zero-GBfQ5d/REPORT.md)

1. **정확한 이동.** 가우스 적분에서 실수 평행이동을 수행한 뒤 해석함수의 일치 정리를 적용했다. 모든 s,w∈ℂ와 ε>0에서 다음 식이 성립한다. 수직선 위 ξ의 유계성과 가우스 적분의 매개변수별 전해석성도 증명에 포함된다. [XiLine.lean](XiLine.lean)

   $$X_\varepsilon(s+iw)=\frac{e^{-w^2/\varepsilon}}{\sqrt{\pi\varepsilon}}\int_{\mathbb R}e^{-v^2/\varepsilon}\xi(s+iv)e^{2wv/\varepsilon}\,dv.$$

2. **감마 인자의 상대오차.** $s_T=2+iT$, $U_T=\tfrac12\log(s_T/(2\pi))$, $P(s)=s(s-1)\Gamma_{\mathbb R}(s)/2$로 두고 $D_T(v)=e^{-ivU_T}P(s_T+iv)/P(s_T)$를 사용했다. $T>r\ge |v|$에서 다음 상계가 성립한다. 전체 실수축에서 $|D_T(v)|\le e^{8|v|}$이므로 고정 v에서 취한 극한을 가우스 적분 안으로 넘길 수 있다. [LineSlope.lean](LineSlope.lean) · [RelativeLimit.lean](RelativeLimit.lean)

   $$|D_T(v)-1|\le\frac{7+r}{T-r}e^{8r}|v|.$$

3. **하나의 높이열과 극한 함수.** 원군의 가산 곱의 콤팩트성과 절대수렴으로 모든 고정 실수 v에 대해 동시에 $\zeta(2+i(T_j+v))\to\zeta(2+iv)$인 $T_j\to\infty$를 얻었다. $s_{T_j}+\varepsilon U_{T_j}/2$ 주변에서 X를 비영 인자로 정규화한 함수가 다음 전해석함수로 국소 균등수렴한다. 계수 공식은 가우스 적분과 절대수렴하는 합의 순서 교환으로 증명했다. [위상 재귀](LineRecurrence.lean) · [급수 공식](Profile.lean) · [국소 균등수렴과 실제 X로의 연결](MovingProfile.lean)

   $$F_\varepsilon(z)=\sum_{n=1}^{\infty}n^{-2-z}\exp\!\left(-\frac{\varepsilon}{4}(\log n)^2\right).$$

4. **극한 함수의 영점.** $|F_\varepsilon(z)|\le\zeta(2)\exp(|z|^2/\varepsilon)$이고 실축에서 $F_\varepsilon(x)\to1$인 동시에 $F_\varepsilon(0)>1$이다. 영점이 없다면 전해석 로그 g가 존재한다. Borel–Carathéodory 부등식과 다항 성장에 대한 Liouville 정리에 의해 g는 차수 2 이하의 다항식이다. 실축에서 $\Re g(x)=\log|F_\varepsilon(x)|\to0$이므로 실수 다항식 $\Re g(x)$는 항등적으로 0이다. 원점값과 모순이다. [일반 영점 보조정리](FiniteOrderZero.lean) · [실제 급수에의 적용](ProfileZero.lean)

5. **임의 반경 밖 비실근.** 극한 영점 c 주위의 작은 원에서 |F|의 최솟값은 양수다. 국소 균등수렴과 역수의 최대 절댓값 원리에 의해 충분히 큰 모든 j에 대해 같은 닫힌 원판 안에 이동 함수의 영점 $w_j$가 있다. 실제 X의 영점 $s=s_{T_j}+\varepsilon U_{T_j}/2+w_j$의 실수부는 무한대로 간다. 실제 H로 돌아가면 $z=-2i(s-1/2)$, $\operatorname{Im}z=1-2\Re s$다. 따라서 지정한 R>0마다 $\operatorname{Im}z<-R$인 영점이 생긴다. [고정 원판의 영점](ZeroTransfer.lean) · [최종 증명](NewmanMain.lean)

이 논증은 ε를 양의 실수로 고정한 뒤 높이를 무한대로 보낸다. ε=0을 대입할 수 없으며 시간 0의 RH는 이 결과의 귀결에 포함되지 않는다. 증명에 제타 영점에 관한 RH·qRH 가정이나 외부 RH 증명 코드는 사용하지 않았다. 알려진 Newman 하한의 자급형 재증명은 예, 최선 상계 개선과 RH의 잔여 축소는 모두 아니오다.

## 검증과 재현

Lean 4.36.0 커밋 `611c117b`와 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`에서 빈 빌드 디렉터리를 만들고 34개 Lean 소스를 다시 컴파일했다. 검색 경로는 새 빌드와 고정 Mathlib 패키지들로 구성했다. 모든 모듈에 `-DwarningAsError=true -DautoImplicit=false`를 적용했고 컴파일 오류와 경고는 각각 0건이었다. 지정 금지 토큰의 소스 스캔 결과도 0건이다.

감사 모듈에서 90개 선언의 공리를 출력해 허용 목록과 기계적으로 대조했다. 두 최종 정리의 공리는 각각 `[propext, Classical.choice, Quot.sound]`이다. lean4export 3.1.0으로 이 90개 선언과 의존성을 내보낸 뒤 `unpermitted_axiom_hard_error: true`로 nanoda를 실행했다. **60,225개 선언을 오류 없이 검사했고 종료 코드는 0이었다.** 이 수치는 Mathlib 의존성을 포함한 전체 검사 수다. 선언 타입과 원문의 의미 대조는 작성자의 판단으로 기록했으며, 사람의 독립 심사는 별도다. [검증 로그](reproduction.log) · [검사 설정](kernel.json) · [의미 대조 기록](statement-audit.ndjson)

아래 명령은 이 보고서가 있는 실행 폴더에서 수행한다. 처음 두 줄은 보존한 소스·검사 기록을 확인한다. 마지막 줄은 매번 새 하위 폴더에서 전체 빌드, 공리 대조, 내보내기와 엄격 커널 검사를 수행한다. 재현에 필요한 로컬 도구와 Mathlib 캐시 경로는 스크립트에 명시했다.

~~~sh
shasum -a 256 -c SOURCE.sha256
shasum -a 256 -c RECEIPT.sha256
sh reproduce.sh
~~~

[재현 스크립트](reproduce.sh) · [소스 해시](SOURCE.sha256) · [검증 영수증](RECEIPT.sha256)
