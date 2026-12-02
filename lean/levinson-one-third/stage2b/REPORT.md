# Levinson Stage 2B · Young의 보조정리 7과 3

## 인증 명제

$L=\log X, M=X^\theta, m=\log M$로 둔다. 이름공간은 `Levinson.Young`이다.

| 모듈과 정리 | 검증할 수 있는 내용 |
|---|---|
| [ReciprocalZeta.lean](ReciprocalZeta.lean) · `reciprocal_polylog` | 어떤 $d,C>0$에 대해 $\Re s\ge 1-d/\log(3\lvert\Im s\rvert+2)$ 전체에서 정칙인 정규화 역제타의 노름이 $C(1+\log(3\lvert\Im s\rvert+2))^5$ 이하이다. `reciprocal_agrees`, `reciprocal_at_one`, `reciprocal_deriv_one`이 각각 원래 역수와의 일치, 극점 연장값 0, 도함숫값 1을 준다. |
| [DoubleResidue.lean](DoubleResidue.lean) · `young_lemma_seven` | 독립인 두 복소 이동의 노름이 $K/m$ 이하일 때 원문 식 (6.4)의 이중 Perron 적분에 대한 합산 오차를 증명한다. Lean 지표 $i,j\ge0$은 원문 차수 $i+1,j+1$에 해당한다. Stage 2A 커널이 이미 두 팩토리얼을 곱하므로 `factorialPerronJ`는 원문의 $(i+1)!(j+1)!J_{\alpha,\beta}(M)$이다. |
| [ShiftedMoment.lean](ShiftedMoment.lean) · `young_lemma_three` | 고정 $0<\theta<1/2, K>0$와 $P\in\mathbb R[x]$, $P(0)=0,P(1)=1$에 대해 실제 Stage 1 몰리파이어의 평활 모멘트가 닫힌 쌍원판 전체에서 $c_{\alpha,\beta}\int w+O(X/L)$이다. |

**보조정리 7의 끝점.** 원문 차수를 $a,b\ge1$이라 하고 $D_a(z,u)=a u^{a-1}+zm u^a$로 두면, 증명된 주항은
$$
 a!b!J_{\alpha,\beta}(M)
 =m^{a+b-1}\int_0^1 D_a(\alpha,u)D_b(\beta,u)\,du
   +O_{a,b,K}(m^{a+b-2}).
$$
$a=b=1$에서는 주항이 $m\int_0^1(1+\alpha m u)(1+\beta m u)\,du$이고 오차 상수는 $M,\alpha,\beta$와 독립이다. `monomialDensity_deriv`가 위 밀도를 원문의 보조변수 도함수와 연결한다. `factorialPerronJ_expand`는 $n>M$ 항의 소멸을 포함한 실제 적분 전개를 증명한다. 두 등고선을 순서대로 옮기며 생기는 혼합항은 `expanded_circle_error`에서, $1/n$으로 가중한 등고선 오차의 합은 `summed_contour_error`에서 제어한다. $y=\sqrt{1+\log(M/n)}$로 두고 높이를 $e^{by}$로 잡아 각 항의 오차를 $O((1+\log(M/n))^{-2})$에 흡수한다. `contourTail_sum`은 그 가중합을 3 이하로 제한한다. 마지막 합과 적분의 차이도 `young_lemma_seven`의 오차에 들어 있다. [Young §6, 식 (6.4)](https://arxiv.org/pdf/1002.4403#page=6)

**보조정리 3의 양화사.** $P,\theta,K$를 고정하면 필요한 도함수 차수 $J$가 먼저 정해진다. 각 $W\ge0$에 대해 상수 $C\ge0$와 충분히 큰 $X$의 문턱이 존재한다. 그 뒤에 모든 `Window X W J w`, 모든 실수 $R$, 모든 $\lvert\alpha\rvert,\lvert\beta\rvert\le K/L$을 양화한다. `Window`는 매끄러움, 지지 $[X/4,2X]$, $j\le J$에서의 도함수 상계 $W(X/L)^{-j}$를 담는다. 진폭 조건은 지지 위의 $\lvert w\rvert\le1$이다. 이 조건을 만족하는 복소 가중치도 허용한다. 오차 상수와 $X$의 문턱은 $P,\theta,K,W$에 의존할 수 있다. [Young §2–3, 식 (3.1)–(3.3)](https://arxiv.org/pdf/1002.4403#page=2)

**겉보기 극의 소거.** $q=\alpha+\beta$라 하고 $D(z,u)=P'(u)+zmP(u)$로 두면 `momentConstant_integral`이 주는 계수는
$$
 c_{\alpha,\beta}
 =1+\theta^{-1}\left(\int_0^1 e^{-Lqv}\,dv\right)
        \int_0^1 D(-\beta,u)D(-\alpha,u)\,du .
$$
`polynomial_projection_main`은 각 분리된 유수를 평가한다. `moment_twisted_integrals`와 `dual_ratio_shift`가 각각 실제 몰리파이어 전개와 블록 안의 쌍대 감마비를 공급한다. `polynomial_cross_term`은 $\int_0^1 PP'=1/2$를 증명하고, `combine_main_dual`은 두 단순극을 소거한다. `young_shifted_separated`가 두 바깥 원에서 오차를 증명하며, `young_lemma_three`가 실제 모멘트와 주항의 차이에 복소 최대절댓값 원리를 두 번 적용한다. $q=0$이면 첫 적분은 1이다. [Young §5, 식 (5.2)–(5.3)](https://arxiv.org/pdf/1002.4403#page=5)

## 검증 기록

- Lean 4.36.0 및 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`에서 세 모듈을 처음부터 다시 빌드했다. 공개 정리 55개의 선언별 공리를 검사했다. 세 핵심 정리에 나타나는 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 세 모듈의 소스 정적 검사에서 `sorry`, `admit`, `axiom`, `native_decide`는 각각 0건이다. [선언 목록](decls.txt) · [공리 출력](axioms.log) · [환경](version.log)
- 엄격 모드 `nanoda_bin`이 내보내기 의존 선언 **68,987개**를 오류 없이 검사했다. `proofs.ndjson`의 SHA-256은 `5d1741b97f1a96725fd6267b85eb598527c121a718376e9f5602af39a668a78a`이다. [커널 출력](nanoda.log) · [결과 영수증](RECEIPT.sha256) · [소스 해시](SOURCE.sha256)
- 미형식화 문헌 입력은 0개다. 로컬 `ClassicalRegion`의 고전 무영점 영역과 `VkGrowthPow`의 성장 추정에서 출발한다. 보조정리 7의 등고선 오차와 보조정리 3의 경계 추정은 이 실행의 증명 항에 포함된다. 원문과 시그니처의 의미 대조는 작성 세션의 판단으로 기록했다. [의미 대조](STATEMENT_AUDIT.ndjson) · [전개된 시그니처](signatures.log)

두 새 디렉터리에서 각각 빌드와 엄격 커널 검사를 수행했다. 두 실행의 `proofs.ndjson` 645,557,914바이트가 바이트 단위로 일치했고 `RECEIPT.sha256`도 동일했다. 프로젝트 루트에서 실행 폴더의 `env.sh`로 `import ShiftedMoment`를 시험하여 최종 두 정리의 공리 목록을 다시 확인했다. [첫 실행](replay.5tgt01/RECEIPT.sha256) · [두 번째 실행](replay.W9vCJT/RECEIPT.sha256)

## 재현

아래 명령은 이 보고서가 있는 디렉터리에서 실행한다. 새 `replay.XXXXXX/`에 세 모듈을 순서대로 빌드하고 선언의 공리를 조사한 뒤 원시 증명 내보내기를 엄격한 독립 커널로 검사한다. 루트의 영수증이 있으면 새 영수증과 바이트 단위로 비교한다.

```sh
shasum -a 256 -c SOURCE.sha256
shasum -a 256 -c RECEIPT.sha256
sh reproduce.sh
```

고정 환경과 입력 파일은 [DEPENDENCIES.sha256](DEPENDENCIES.sha256), 검사기 설정은 [kernel.json](kernel.json), 전체 재현 절차는 [reproduce.sh](reproduce.sh)에 있다. Stage 1과 2A의 소스 목록, 해당 단계에서 읽는 캐시, 기반 Track A 캐시의 해시를 확인한다. 빌드 옵션은 `-DwarningAsError=true -DautoImplicit=false`이다. [시그니처 검사](signature-check.txt)는 선형/선형 Perron 항과 $P(x)=x,\theta=1/4,\alpha=\beta=0$인 실제 모멘트를 별도로 인스턴스화한다.

Stage 3의 이동변수 미분과 평활 제거, Stage 4의 매개변수 산술 및 Levinson의 최종 비율 부등식은 후속 범위다.
