# R-Map B2a · 양의 연속 Beurling 소수 측도

2026-11-30 · [결합 정리](B2a.lean) · [B2 장벽 카드](cards/B2-Beurling.md) · [소스 해시](SOURCE.sha256) · [재현 스크립트](reproduce.sh)

## 증명한 내용

`B2.continuous_beurling_counterexample`는 연속 소수 밀도 하나를 증인으로 제시한다. 정수 측도는 그 밀도로부터 소수 거듭제곱과 합성곱 지수를 순서대로 취한 후 $x=e^t$로 옮겨 정의한다. 모든 $x\ge1$에서 측도 자체의 값 $dN([1,x])=x/4+3/4$를 확인했다. 특히 단위 원자가 주는 $N(1)=1$이 포함된다. $\Re s>1$에서 같은 측도의 Mellin 변환은 절대수렴하는 오일러 지수 및 유리함수 $F(s)=(s-3/4)/(s-1)$와 일치한다. $F$의 유리형성과 $\rho=3/4$에서의 해석성, 영점 및 $1/2<\Re\rho<1$도 최종 정리에 들어 있다.

| 파일 | 증명의 역할 |
|---|---|
| [PrimeDensity](PrimeDensity.lean) | 양의 계수 급수로 로그 좌표의 소수 밀도 $p$를 구성한다. 연속성, $t\ge0$에서의 엄격한 양성, $\sum_{m\ge1}p(t/m)/m^2=q(t)$를 증명한다. |
| [PrimePowers](PrimePowers.lean) | $t\mapsto mt$로 옮긴 소수 측도의 가중합을 계산한다. 가중치 $1/m$와 변수변환의 $1/m$가 밀도 등식의 제곱 분모를 준다. |
| [Band](Band.lean) · [Euler](Euler.lean) | $q(t)=\int_{3/4}^1 e^{ut}\,du$를 확인한다. $\Re s>1$에서 절대적분 가능성을 보이고 Fubini와 복소 로그의 적분으로 $\exp(\int e^{-st}q(t)\,dt)=F(s)$를 얻는다. |
| [Generated](Generated.lean) | 로그 좌표에서 실제 덧셈 합성곱의 모든 차수를 합한다. 0차는 $\delta_0$이다. 생성된 측도의 Laplace 변환이 원래 측도 변환의 지수함수임을 증명한다. |
| [Uniqueness](Uniqueness.lean) · [Integers](Integers.lean) | 비교 측도 $\delta_0+\frac14 e^t\mathbf1_{t>0}dt$의 변환을 별도로 구한다. 두 측도에 $e^{-2t}$를 곱해 유한 측도로 만든 후 $s=2+iy$ 전체에서 특성함수가 같음을 사용해 측도 동일성을 얻고 계수식을 적분한다. |
| [B2a](B2a.lean) | 실제 크기 좌표에서 소수 측도의 국소 유한성과 원자 부재, 각 소수거듭제곱 항의 적분 가능성, 급수의 절대수렴, Mellin 변환, 정확한 계수식, 연속 영점을 결합한다. |

## 재현

프로젝트 루트에서 아래 명령을 실행한다. 소스 해시와 Mathlib 커밋 확인 후 매번 새로운 `replay.XXXXXX`에서 로컬 모듈을 처음부터 컴파일한다. 고정 Mathlib 및 그 패키지의 캐시는 공유한다. `Check.lean`이 정리의 타입과 공리를 출력하고 `leanexport`가 증명 의존 선언을 내보낸다. `kernel.json`은 허용 목록 밖 공리를 오류로 처리한다.

~~~sh
sh .runs/rmap-b2a.vJedXG/reproduce.sh
~~~

B2b의 이산 DMV 정리와 그 진동 결론은 기존 문헌 카드에 기록되어 있다. [이산 DMV 카드](../rmap-b2-plan.eBgOn7/cards/B2b-DMV.md)


## 검증 결과

Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`에서 9개 모듈이 경고 오류 빌드를 통과했다. 내보낸 14개 정리 각각의 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 엄격한 `nanoda_bin`이 의존 선언 48,412개를 오류 없이 검사했고, 소스와 증명 스트림 해시 대조를 포함한 재현 스크립트의 종료 코드는 0이다. `proofs.ndjson`의 SHA-256은 `c8459af5eb0c9fdcafe5261de63fa1eaf5afdf447b8bf31724bfb01186614a2d`이다. [빌드 및 해시 대조 로그](reproduction.log) · [타입과 공리](replay.S0gLQq/Check.log) · [독립 커널 로그](replay.S0gLQq/nanoda.log) · [검사 대상 해시](replay.S0gLQq/RECEIPT.sha256)
