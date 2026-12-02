# Levinson 자체 구현 트랙 · Stage 3–4

`Levinson.proportion_gt_one_third`는 실수 높이 \(T\to+\infty\)에서 \(1/3<\liminf N_0(T)/N(T)\)를 증명한다. 공개 선언의 자유 매개변수와 가정은 0개다. \(N(T)\)는 \(0<\Re\rho<1,\ 0<\Im\rho<T\)인 Mathlib `riemannZeta`의 영점을 해석적 중복도로 합산한다. \(N_0(T)\)는 같은 합에 \(\Re\rho=1/2\) 조건을 더한다. 독립 타입 검사 파일은 최종 명제와 두 계수 정의, 구체적인 블록 모멘트 타입을 각각 검사한다. [최종 정리](LevinsonFinal.lean) · [타입 검사](SignatureAudit.lean) · [영점 계수 원본](../levinson-stage1.BLDvlc/ZeroCounts.lean)

## 평활 모멘트에서 이진 블록까지

| 정리 | 증명 내용 |
|---|---|
| [`smooth_moments`](DifferentiateMoment.lean) | Stage 2B의 `young_lemma_three`에 \(\alpha=(-R+z)/L,\ \beta=(-R+z')/L,\ L=\log X\)를 대입한다. 단위원에서 \(f(0)+d f'(0)\)를 주는 Cauchy 적분을 두 번 적용한다. \(d=1\)이면 \(V=\zeta+\zeta'/L\)의 평활 모멘트는 \(c\int w+O(X/L)\)이고 \(d=0\)이면 \(\zeta\)의 평활 모멘트는 \(O(X)\)이다. [Cauchy 적분](CauchyWindow.lean) · [제타 곱](MomentIntegrand.lean) · [주항](MomentKernel.lean) |
| [`young_lemma_three_length`](LengthWindow.lean) | 고정 \(0<\theta<1/2\)에서 길이 \(Y^\kappa\)의 지수 \(\theta/2\le\kappa\le\theta\)에 균등한 추정을 증명한다. \(\kappa\)는 오차 상수와 높이 문턱을 선택한 뒤 양화한다. 비대각항과 밀린 등고선에는 최대 길이 \(Y^\theta\)를 쓰고 이중 유수의 분모에는 \(\log M\ge(\theta/2)\log Y\)를 쓴다. 기존 Stage 2A·2B의 선언을 그대로 불러온다. |
| [`block_moments`](RemoveWeight.lean) | \(D=X/\log X\)로 두고 하측 절단은 \([X,2X]\)에 지지시키며 \([X+D,2X-D]\)에서 1로 만든다. 상측 절단은 \([X-D,2X+D]\)에 지지시키며 \([X,2X]\)에서 1로 만든다. 두 절단의 값은 항상 0과 1 사이이고 질량을 \(X\)로 나누면 모두 1에 수렴한다. 비음수 모멘트 밀도의 이진 평균을 끼워 `main`과 `bounded`를 얻는다. [절단과 도함수 예산](SmoothBlock.lean) · [적분 부등식](BlockSandwich.lean) |

상측 절단은 \(2X\) 바깥까지 양수이므로 원래 높이 \(X\)의 `Window`에 속할 수 없다. 두 절단 모두 \(Y=2X,\ s=\log Y/\log X\)에서 처리했다. \((R,\theta,d)\)를 \((Rs,\theta/s,ds)\)로 바꾸면 \(Y^{\theta/s}=X^\theta\), \(Rs/\log Y=R/\log X\), \(ds/\log Y=d/\log X\)가 정확히 성립한다. 따라서 적분하는 제타 함수, 도함수 계수, 유한 몰리파이어가 블록 전체에서 일치한다. \(s\to1\)일 때 주항 적분의 연속성이 원래 \(c\)를 돌려준다. Young의 식 (1.3), 정리 2, 보조정리 3 및 식 (3.4)와 대조했다. [Young (2010), §§1–3](https://arxiv.org/pdf/1002.4403)

## 매개변수와 최종 환원

\(P(u)=u,\ Q(v)=1-v\)에서 사용한 상수는

\[
 c=1+\frac1\theta\int_0^1 e^{2Rv}\int_0^1
 \big[(1-v)+\theta u(R(1-v)-1)\big]^2\,du\,dv .
\]

\(R=13/10,\ \theta=499/1000\)을 대입하고 두 적분을 원시함수로 계산하면

\[
 c=1+\frac{1000}{499}\left(\frac{342081169}{2636400000}e^{13/5}
                    -\frac{141334314041}{131820000000}\right).
\]

상계에는 \(e^{13/5}=(e^{13/20})^4\)와 유리 Taylor 나머지 상계를 사용했다. \(e^{13/15}\)의 하계에는 비음수 Taylor 부분합을 사용했다. `parameter_certificate`가 \(1\le c<237/100<e^{13/15}=e^{2R/3}\)과 \(1/3<1-\log c/R\)을 함께 증명한다. 이 여유와 두 블록 모멘트를 Stage 1 환원에 대입하면 최종 정리가 나온다. [산술 인증](ParameterCertificate.lean) · [Stage 1 환원](../levinson-stage1.BLDvlc/LevinsonReduction.lean)

## 재현 및 검증

- Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`에서 `-DautoImplicit=false -DwarningAsError=true`로 10개 증명 모듈과 별도 타입 검사를 통과했다. 첫 빌드와 새 재빌드의 10개 `.olean`도 각각 SHA-256이 일치했다. [환경](version.log) · [재빌드 기록](final-replay.log) · [시그니처](signatures.log)
- 공개 정리 43개를 내보냈고, 엄격 모드 `nanoda_bin`이 의존 선언 **70,093개**를 오류 없이 검사했다. 최종 정리의 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 증명 및 타입 검사 소스에서 `sorry`, `admit`, `axiom`, `native_decide`는 0건이다. [선언 목록](decls.txt) · [엄격 모드 설정](kernel.json)
- `proofs.ndjson`의 SHA-256은 `c95a7030245a27826c26f89deff3d05e3884ee3a2fe5ba2bd85d29e86114308c`이다. 첫 빌드에서 다시 내보낸 증명 스트림과 새 디렉터리에서 재빌드한 증명 스트림의 해시가 일치했다. [내보내기 교차 확인](local-export.sha256)
- 미형식화 문헌 입력은 0개다. 이 실행은 기존 Stage 1·2A·2B 캐시를 사용했다. 원문과 Lean 선언 사이의 의미 대조는 작성 세션의 판단이며, 이 실행에 대한 별도 세션 심사는 대기 중이다.

프로젝트 루트에서 아래 명령을 실행하면 고정 의존성 해시를 대조한 뒤 새 `replay.XXXXXX`에 증명 모듈 10개를 처음부터 빌드하고 타입, 공리, 증명 내보내기와 엄격 커널을 검사한다. 마지막으로 새 영수증을 이 실행의 영수증과 바이트 단위로 대조한다.

```sh
sh .runs/levinson-final.fVzy9c/reproduce.sh
```

[소스 해시](SOURCE.sha256) · [의존성 해시](DEPENDENCIES.sha256) · [결과 영수증](RECEIPT.sha256) · [커널 출력](nanoda.log) · [선언별 공리](axioms.log) · [의미 대조 기록](STATEMENT_AUDIT.ndjson)
