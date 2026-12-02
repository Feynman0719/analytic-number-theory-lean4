# 대조 과제 1단계 · 2026-11-29

조사 환경은 Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842이다. 버전은 설정과 Git에서 확인했다. 조사만 수행했다. 컴파일, 공리 출력, nanoda, 수치 계산은 수행하지 않았다.

| 대상 | 조사한 소스와 판정 |
|---|---|
| T1 | PNT 471f10c8164d59ed782680c5cd5d884e632e43c9, PrimeNumberTheoremAnd/StrongPNT.lean의 ZetaZeroFree1은 높은 영역을 증명한다. ZFR 4c38d98acbd1d02eff23f3f7081627e5316b3d64, Solution.lean의 AlpogeRHCore1.zeroFreeRegion은 s ≠ 1 전체에 적용된다. Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean의 riemannZeta_one_ne_zero가 Lean에서의 나머지 한 점을 처리한다. 제외. |
| T2 | 같은 PNT, 같은 파일의 StrongPNT가 실수 atTop에서 정확히 목표 오차항을 증명한다. 해당 프로젝트의 Mathlib 고정 커밋도 일치한다. 제외. |
| T3 Littlewood | salt 9a14110f9fdfc7427f93284203aca1582b00e12a, Salt/Vk/Littlewood.lean의 Salt.Vk.zeta_zero_free_region_littlewood. 영점 실수부의 비엄격 상계에서 상수를 절반으로 줄이면 닫힌 영역 비소거가 따른다. 제외. |
| T3 Ingham | 정확한 로그 5승의 무조건부 증명 선언은 미확인. expdb e5010ca118ad2402771327354fff9ffb4c1e4d74의 blueprint/src/python/literature.py에 있는 add_zero_density_ingham_1940은 문헌 데이터이다. Expdb/Fourier/L2Integral.lean의 Expdb.l2_integral_estimate는 부분 재사용 후보다. |

선정 문헌은 Titchmarsh, The Theory of the Riemann Zeta-Function, 2판 정리 9.19(B), 원논문은 Ingham (1940), doi:10.1093/qmath/os-11.1.201. 교과서 PDF와 비교한 외부 저장소 사본을 이 폴더에 두었다. 현대 증명 및 명시적 오차 예산은 https://arxiv.org/html/2507.15184v1 참조.

미컴파일 목표 초안. 모든 유한 부분집합에 같은 상계를 요구한다. 전체 영점 집합이 유한하고 각 영점의 소멸차수가 유한하므로 중복도 포함 전체 계수와 동치이다.

```lean
import Mathlib

set_option autoImplicit false
open scoped BigOperators

theorem control_ingham_density :
    ∃ C : ℝ, 0 < C ∧
      ∀ σ T : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 2 ≤ T →
      ∀ S : Finset ℂ,
        (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧
          0 < ρ.im ∧ ρ.im ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 5 := by sorry
```

남은 증명 묶음은 영점 계수와 경계, 직사각형 Littlewood 공식, 뫼비우스 다항식의 모멘트, 제타 4차 모멘트, Gabriel의 두 변수 적분 볼록성, 양 끝 수직선 보간과 균등 재합산이다. 고정 Mathlib의 확인된 출발점은 Mathlib/NumberTheory/LSeries/ZetaZeros.lean, Mathlib/Analysis/Analytic/Order.lean, Mathlib/Analysis/Complex/JensenFormula.lean이다. 깊은 입력을 가설로 남긴 결과는 부분 성공에만 집계한다.

측정 기준은 경고를 오류로 처리한 빌드, 세 표준 공리 확인, nanoda 무오류, 명제 대조 감사 통과이다. 회차별로 증명 선언 수, 남은 보조정리, 시간, 막힌 원인을 기록한다. 이번 회차는 새 증명 선언 0개, 도입한 미형식화 입력 0개, 감사 pending이다.
