# Young 보조정리 3의 Stage 2A

2026-11-30 · Lean 4.36.0 · Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842

Young의 보조정리 4·5와 §6의 첫 번째 등고선 이동을 증명했다. \(0<\theta<1/2\)를 고정하고 \(M=T^\theta,\ L=\log T,\ q=\alpha+\beta\)로 둔다. 임의의 고정 \(K>0\)에 대해 \(|\alpha|,|\beta|\le K/L,\ |q|\ge 1/(KL)\)인 충분히 큰 모든 \(T\)에서 두 로그 절단 대각합은 각각 \(s=0\)의 유수와 \(O_{K,\theta,i,j,w}(T^{1-\nu})\)로 분리된다. 여기서 \(\nu=(1-2\theta)/64>0\)이다. 상수와 충분히 큰 높이의 문턱은 존재형이다. [Young 저자 원고, 보조정리 4·5 및 §6](https://arxiv.org/pdf/1002.4403) · [출판본](https://doi.org/10.1007/s00013-010-0199-9)

## 검토할 정리

| 모듈 | 커널로 검사한 내용 |
|---|---|
| [GammaRatio.lean](GammaRatio.lean) | 디감마 점화식과 복소 직선을 따른 적분으로 두 감마 인자의 비를 제어한다. 높이의 복소 원판에서 Cauchy를 적용한 뒤 실수 높이로 제한해 \(j\)차 도함수에서 높이의 \(j\)제곱을 절약한다. `real_height_derivative` |
| [ProductAFE.lean](ProductAFE.lean) | Mathlib의 완성 제타 함수방정식과 직사각형 Cauchy 공식에서 두 평활 급수와 정확한 쌍대 감마비를 얻는다. 높은 수평변과 수직선 꼬리는 가우스 감쇠로 처리한다. `product_afe`는 모든 자연수 \(A\)에서 두 무한급수를 뺀 실제 제타 곱의 오차를 \(C_A T^{-A}\)로 제어한다. |
| [TwistedDiagonal.lean](TwistedDiagonal.lean) | `twisted_diagonal`은 \((h/k)^{-it}w(t)\zeta(1/2+\alpha+it)\zeta(1/2+\beta-it)\)를 적분해 두 \(hm=kn\) 급수와 균등 \(O_A(WT^{-A})\)를 얻는다. \(h,k\ge1,\ hk\le T^{2\theta}\)이다. `offDiagonal_rapid`는 비대각항의 절대수렴과 그 합의 상계를 함께 준다. |
| [LogPerron.lean](LogPerron.lean) | `log_perron`은 양의 모든 정수 로그 차수에 대해 역 Mellin 변환을 증명하며 절단점 \(M/h=1\)에서의 값은 0이다. |
| [DiagonalEuler.lean](DiagonalEuler.lean) | `diagonal_euler`는 같은 정수 \(hm=kn\)의 양쪽 약수합에서 네 제타 인자와 곱 \(A\)를 얻는다. 네 지수의 실수부가 \(3/8\) 이상이면 소수별 보정항과 1의 차이는 균등 \(O(p^{-3/2})\)이다. `arithFactor_regular`와 `arithFactor_at_origin`이 정칙성 및 \(A_{0,0}(0,0,0)=1\)을 제공한다. |
| [DiagonalShift.lean](DiagonalShift.lean) | `finite_diagonal_integral`은 보조정리 5의 두 대각합 각각에 유한 뫼비우스 가중치를 곱해 합산한 결과가 `logDiagonal`의 적분임을 증명한다. `initial_log_diagonal`은 두 Perron 역변환과 초기 \(s\) 적분의 절대수렴 교환을 거쳐 같은 양을 복원한다. `log_diagonal_residue_power`와 `dual_log_diagonal_residue_power`가 이 양의 최종 오차를 제어한다. |

## 식과 적용 범위

- \(w\)의 지지는 \([T/4,2T]\) 안에 있고 \(\Delta=T/\log T\)이다. `Window T W j w`는 매끄러움과 \(0\le r\le j\)에서 \(\|w^{(r)}\|_\infty\le W\Delta^{-r}\)를 요구한다. 원하는 오차 차수마다 유한한 \(j=j(A,\theta)\)를 선택한다. `twisted_diagonal`의 명시적 이동 분리 조건은 \(12/T\le |q|\)로, 위 로그 척도 조건에서 충분히 큰 \(T\)에 성립한다.
- 비대각에서 \(2\sqrt{hkmn}\,|\log(hm/kn)|\ge1\)이다. \(2r\)회 부분적분과 \(\Re s=r+3\)으로의 오른쪽 이동을 함께 사용하면 항별 상계에서 \(m^{-2}n^{-2}\)를 남길 수 있다. 높이 지수의 감소량이 \(r(1-2\theta)\)라서 임의의 고정 \(A\)를 흡수한다.
- \(a=1/2+\alpha,\ b=1/2+\beta,\ U=d+iy,\ V=d+iz\)로 두면 초기선의 제타 비는
  \[
  \frac{\zeta(1+U+V)\,\zeta(1+q+2s)}
       {\zeta(1+\alpha+U+s)\,\zeta(1+\beta+V+s)}.
  \]
  \(e^{s^2}(1-4s^2/q^2)\zeta(1+q+2s)\)를 \(s=-q/2\)에서 해석적으로 연장한다. `cancelled_agrees`는 극 밖에서 원식과의 일치를 증명한다. `diagonal_shift`는 초기선과 유수의 차이가 왼쪽 수직선 적분이라는 등식을 준다. \(d=1/16,\ \ell=-d+2\nu\)를 택해 \(\Re s=2\)에서 \(\ell\)로 옮긴다. \(M^{2d}\), 적분 길이 \(O(T)\), 이동 분리에 따른 \(|q|^{-2}\) 손실을 모두 포함한 절약이 \(\nu\)다.
- 코드의 \(i,j\ge0\)는 로그 차수 \(i+1,j+1\)을 뜻한다. `cutCoeff`에는 \(\mu(h)h^{-1/2}{\bf1}_{h\le M}(\log(M/h))^{j+1}\)이 들어간다. `logKernel`에는 대응하는 계승과 \(1/(2\pi)\)가 포함된다. 쌍대항은 \((\alpha,\beta)\mapsto(-\beta,-\alpha)\)로 보내고 \(X_{\alpha,\beta,t}\)를 \(t\) 적분 안에 유지했다. 각 정리는 고정한 \(\theta\)에 대해 적용한다.
- \(q=0\)으로의 정칙 연장, 두 Perron 변수에서의 보조정리 7 및 보조정리 3의 \(O(T/\log T)\) 결론은 Stage 2B에 남는다.

## 검증 결과

- 신규 6개 모듈과 Stage 1의 2개 의존 모듈을 Lean 4.36.0에서 `-DwarningAsError=true`로 재빌드했다. 신규 소스의 `sorry`, `admit`, `axiom`, `native_decide` 토큰은 각각 0건이다. [빌드 로그](final-build.log) · [환경](version.log) · [실행 파일 지문](tool-hashes.log)
- 공개 정리 99개에서 각각 `propext`, `Classical.choice`, `Quot.sound`만 출력됐다. 이들을 함께 내보낸 `proofs.ndjson`에 대해 `nanoda_bin`이 엄격 모드로 61,019개 선언을 오류 없이 검사했다. [공개 정리 목록](decls.txt) · [공리 조회](axioms.log) · [커널 로그](nanoda.log)
- 증명 내보내기의 SHA-256은 `f9990ff5a0ce7518671f748c7bfd153ff0bbed905c67ceda3fa23b50b27b447b`이다. 소스 지문 목록의 SHA-256은 `7f362336665d23d74f4280c9f6abe22a198d7fd2a5993cbade3df2a40e491c6b`, 영수증 지문 목록의 SHA-256은 `76fc56f5ed909af4ef4eb4580b39711b405d54e5306ae76c7e9da13f578c46b2`이다. [SOURCE.sha256](SOURCE.sha256) · [RECEIPT.sha256](RECEIPT.sha256)
- 두 개의 새 빌드 폴더에서 소스를 다시 컴파일했다. 두 실행의 증명 내보내기 447,194,423바이트와 영수증 전체가 각각 바이트 단위로 일치했다. [첫 빌드](final-build.log) · [재현 빌드](final-replay.log)

## 의존성과 재현

고정 Mathlib, Stage 1의 `ZeroCounts`·`AuxiliaryCount`, 기존 Ingham·ShortPrimes 캐시를 사용했다. 신규 해석적 결과를 문헌 가설로 도입한 건수는 0건이다. 주요 재사용 선언은 `Levinson.digamma_block`, `ShortPrimes.disc_zeta_growth`, `Salt.SW.rectBI_cif_eq`, `Salt.SW.norm_zeta_inv_cline_le`이다. [Stage 1 소스 지문](../levinson-stage1.BLDvlc/SOURCE.sha256) · [로컬 캐시 지문](../control-storage.YYtnzr/CACHE.sha256)

이 실행 폴더에서 아래 명령으로 같은 입력을 검사하고 새 `replay.XXXXXX`에서 재현할 수 있다. 스크립트는 캐시 지문과 Mathlib Git 커밋을 확인하고 Stage 1의 두 소스와 신규 여섯 모듈을 각각 재빌드한다. 공개 정리별 공리 조회, Lean 내보내기, 세 공리만 허용하는 `nanoda_bin` 검사가 이어진다. 원래 영수증이 있으면 재현 영수증과 바이트 단위로 비교한다. [재현 스크립트](reproduce.sh) · [커널 설정](kernel.json)

~~~sh
shasum -a 256 -c SOURCE.sha256
shasum -a 256 -c RECEIPT.sha256
sh reproduce.sh
~~~
