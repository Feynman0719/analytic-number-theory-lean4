# Conrey–PRZZ Stage 1 검증 결과

2026-11-30. Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`에서 네 목표를 완증했다. 신규 공개 선언 23개(정리 22개와 정의 1개)를 전부 내보냈고 엄격 모드 `nanoda_bin`이 그 전이 의존성을 포함한 57,502개 선언을 오류 없이 검사했다. [커널 원본 출력](nanoda.log) · [영수증](RECEIPT.sha256)

| 모듈 | 증명한 내용 |
|---|---|
| [ShiftedFiber](ShiftedFiber.lean) | 임의의 유한 집합과 복소 가중치에서 정수 이동별 섬유 합이 전체 합과 일치한다. 영이동은 자연수 곱의 일치와 동치이며 대각·비대각 합을 분리한다. |
| [ReducedCongruence](ReducedCongruence.lean) | gcd가 이동을 나누지 않을 때의 빈 섬유, 약분한 합동식과 역원 잉여류, 정수 나눗셈을 통한 좌표 복원 및 원래 지지집합 소속을 증명했다. 약분한 모듈러스 1에서는 각 m,r에 대해 n이 유일하다. (6,10)에서 이동 1은 불가능하고, 이동 4는 m≡4 (mod 5)와 동치다. (4,2)와 (1,1)은 각각 이동 4와 −4의 해다. |
| [ProgressionPoisson](ProgressionPoisson.lean) | Schwartz 함수의 확대와 Haar 적분의 변수변환으로 역수 계수 1/q와 변환 주파수 ℓ/q를 얻었다. 실수 이동 일반형을 정수 a에 특수화했다. q=1이면 모든 실수 이동에서 원 공식을 복원하고, q=5, a=4, ℓ=1의 위상은 exp(2πi·4/5)다. |
| [AfeShiftBlocks](AfeShiftBlocks.lean) | 기존 `branch_exchange`와 복소수의 유한 실차원을 이용해 실제 `branchPair`의 노름 급수가 합가능함을 증명했다. 표준 `HasSum.tsum_fiberwise`로 두 분기 모두 이동별 재합산을 얻었다. 원래의 `BaseShifts`, 창과 양의 지표 조건, `0 < ‖a+b-1‖`을 유지한다. |

## 검증 범위

- [원래 네 목표](../conrey-przz-blueprint.tweuk8/Stage1Targets.lean)의 명제 텍스트를 [타입 감사 파일](SignatureAudit.lean)과 대조한 뒤 각각의 증명 항을 대입했다. 프로젝트 루트에서도 같은 감사를 통과했다. [분기별 타입 출력](signatures.log) · [루트에서 import한 기록](downstream-import.log)
- 네 모듈과 감사 파일을 `-DautoImplicit=false -DwarningAsError=true`로 빌드했다. Lean 환경에서 모듈별 공개 선언을 수집해 소스의 목록과 대조했다. 모든 공리 출력이 표준 세 공리의 부분집합이다. 지정한 10종 토큰은 구현·감사 Lean 파일 8개 모두 0건이다. [23개 선언](decls.txt) · [공리 감사](axioms.log) · [정적 스캔](static-scan.log)
- 기존 Levinson 네 실행의 소스 목록과 최종 의존 목록을 해시 대조했다. 원본 소스·캐시는 읽기만 했다. [원본 대조](baseline.log) · [현재 도구 해시](tool-hashes.log)
- Stage 1의 결론은 AFE의 정확한 재배열과 등차수열 Poisson 공식까지다. 실제 dyadic 가중치에 공식을 적용하고 비영 Fourier 모드의 합을 정량적으로 제어하는 작업은 Stage 2 이후에 남아 있다.

## 파일과 재현

| 대상 | SHA-256 |
|---|---|
| [소스 목록](SOURCE.sha256) | `97141a4dc7e9b07077279306837f54fc7787a7463045f9eee687edd4134d65e7` |
| [커널 입력](proofs.ndjson) · 408,710,222바이트 | `4b3cd3cede6623f6eb45535ce17f5684f7210fdfcdc1947d60232e930d48f748` |

프로젝트 루트에서 실행한다. 첫 명령은 기존 영수증을 확인한다. 두 번째 명령은 새 형제 실행 폴더에 다시 빌드하고 독립 커널 검사까지 수행한다.

```sh
(cd .runs/conrey-stage1.sKd4bS && shasum -a 256 -c SOURCE.sha256 && shasum -a 256 -c RECEIPT.sha256)
python3 .runs/conrey-stage1.sKd4bS/verify.py
```

후속 Lean 파일에서 네 모듈을 함께 사용하려면 `import Stage1`을 쓰고 아래처럼 실행한다.

```sh
sh .runs/conrey-stage1.sKd4bS/env.sh lean -DautoImplicit=false -DwarningAsError=true MyStage2.lean
```
