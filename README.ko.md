# Lean 4 + `nanoda_bin` 해석적 정수론 형식화 아카이브

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![nanoda_bin](https://img.shields.io/badge/Kernel%20Cross--Check-nanoda__bin%20v0.4.32-brightgreen.svg)](https://github.com/ammkrn/nanoda_lib)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-success.svg)](#검증-및-재현)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#라이선스)

[English README](./README.md) · [인터페이스 감사 (`INTERFACE_AUDIT.md`)](./INTERFACE_AUDIT.md) · [Pritsker 문제 1.4 보고서](./lean/pritsker-problem-1-4/REPORT.md)

이 저장소는 **AI 보조 형식화 워크플로우**로 작성한 **18개 Lean 4.36.0 프로젝트**(1,335개 `.lean` 소스)를 고정 **Mathlib**(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) 위에서 `-DwarningAsError=true`, **`sorry` 0건**, **사용자 공리 0건**, 표준 3대 공리 `[propext, Classical.choice, Quot.sound]` 전용으로 컴파일하고, 로컬에서 `lean4export` + `nanoda_bin v0.4.32`(`unpermitted_axiom_hard_error: true`)로 독립 교차 검증한 아카이브입니다.

> **검증 범위 명시**: 표준 3대 공리만 사용한다는 것과 **가설 없는 무조건 정리**라는 것은 다릅니다. 이 저장소는 아래 세 층위를 엄격히 구분합니다:
> 1. **무조건 형식화** (외부 문헌 가설 0건),
> 2. **Layer 1 / Layer 2 분리** — Layer 1(1차원 푸리에 극값 정리)은 무조건이며, Layer 2(산술 귀결)는 명시적 Lean 가설 구조체(`*Input`, [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md) 대조 완료)를 받음,
> 3. **손증명 + 부분 Lean 지원** (Pritsker 문제 1.4).
>
> 이 저장소의 어떤 항목도 리만 가설(RH)의 증명을 주장하지 않습니다.

---

## 외부 코드 출처 표기

아래 프로젝트들은 공개 오픈소스 Lean 형식화의 일부를 활용·적응했습니다(상세 라이선스는 `LICENSE` 및 각 `REPORT.md` 참조):

| 프로젝트 | 참조·활용한 외부 저장소 | 활용 범위 |
|---|---|---|
| `short-interval-primes` | **SALT** (`jyh/salt`) & **PNT+** (`PrimeNumberTheoremAnd`) | 공개 선언 481개 중 462개가 SALT의 VK 무영점 영역 및 PNT+ 보조 모듈 기반. |
| `ingham-zero-density` | **PNT+** (`PrimeNumberTheoremAnd`) | 일부 명시공식·해석 보조정리 활용. |
| `pair-correlation-c1` | **Cheolmin Kim** (`cheolminkimresearch86/ep1-upper-bound`, `ep1-lower-bound`, Apache-2.0) | **Chirre–Gonçalves–de Laat (2020)**의 40차 프라이멀 증인(**Carneiro–Milinovich–Ramos 2023**의 상단 `1.3208`)에 대한 Kim의 Lean 4 형식화와 주기 측도 근사 프레임워크 재사용(Apache-2.0 `LICENSE`/`NOTICE`는 `lean/pair-correlation-c1/notices/`에 보존); 신규 기여는 전역 쌍대 하계 개선. |
| `grh-lean-improvements` | **`lsernau/grh-lean`** (Apache-2.0) | 상위 저장소 내부 보조정리 인터페이스를 겨냥한 독립 대체·상수 강화. |

---

## 1. 무조건 고전 정리 형식화 (외부 문헌 가설 0건)

아래 정리들은 **미형식화 문헌 가설 0건**, 표준 3대 공리 `[propext, Classical.choice, Quot.sound]`만으로 Lean 4에서 완증되었습니다.

| # | 과제 | 핵심 Lean 선언 | 수학적 내용 및 비고 | `nanoda_bin` 선언 수 | 경로 |
|---:|---|---|---|---:|---|
| 1 | **Matomäki–Radziwiłł (2016, *Annals*) 정리 1** | `MR2016.theorem_1` | 실수값 1-유계 곱셈함수 $f$의 짧은 구간 평균값 정리($2\le h\le X$, 명시적 절대상수 $C'=20000$). | 82,089 (오류 0) | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| 2 | **Newman 정리 ($\Lambda \ge 0$, Rodgers–Tao 2020 / Dobner 2020)** | `Newman.realZeroTimes_nonnegative`, `Newman.infinitely_many_nonreal_zeros`, `Newman.nonreal_zero_set_infinite` | 모든 $t<0$에서 $H(t,z)$가 비실근을 무한히 가짐(ODE 없는 수직 가우스 평균·Bohr 회귀·Hurwitz 전이). *(비공허 핵심 정리는 `realZeroTimes_nonnegative`·`infinitely_many_nonreal_zeros`이며, `newman_conjecture`는 보조 래퍼임.)* | 60,225 (오류 0) | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| 3 | **Levinson $\kappa > 1/3$ 정리 (Young 2010)** | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (중복도 포함, 23모듈, Young 이동 모멘트). | 70,093 (오류 0) | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| 4 | **Ingham 영점 밀도 정리** | `control_ingham_density`, `Fourth.shifted_fourth_moment` | $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)}(\log T)^5$ 및 $\zeta$ 4차 모멘트·Littlewood 공식 *(PNT+ 일부 활용)*. | 66,949 (오류 0) | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |
| 5 | **짧은 구간 소수 정리 ($\theta > 5/8$)** | `control_ingham_short_primes` | 모든 $\theta>5/8$에서 $\psi(x+x^\theta)-\psi(x)\sim x^\theta$ 및 $p_{n+1}-p_n \ll_\varepsilon p_n^{5/8+\varepsilon}$ *(대부분 SALT + PNT+ 기반)*. | 80,749 (오류 0) | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| 6 | **Conrey–PRZZ Stage 1 (진행 중)** | `Stage1` (`sum_signed_fibers`, `progression_poisson`, `branch_shift_hasSum`) | 부호 이동 섬유 분해, 등차수열 Poisson 합, 절대 수렴 AFE 이동 재합산. | 57,502 (오류 0) | [`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/) |

---

## 2. 무조건 해석적 반례 형식화 (외부 문헌 가설 0건)

- **경로**: [`lean/rmap-barriers/`](./lean/rmap-barriers/)
- **선언**: `RMap.f2_zero` (57,279 decls), `B2.continuous_beurling_counterexample` (48,412 decls), `RLang.continuous_beurling_weil_witness` (50,525 decls) — 모두 `nanoda_bin` 오류 0.
- **내용**: 홀수 함수방정식 급수 $f_{\kappa_-}$ ($\kappa_- \approx -3.520$)의 $\operatorname{Re}\rho>2$ 영점, 연속 양 Beurling 소수 측도 $\rho=3/4$ 반례, 명시적 음수 Weil 증인 $Q_{B2.F}(g)=-9/4096<0$.

---

## 3. 푸리에 극값 상수 및 정량 개선

> **검증 범위 주의**: 아래 1–4번에서 **Layer 1(1차원 푸리에 극값 정리)**은 외부 가정 0건의 **무조건** 정리이며, **Layer 2(RH/GRH 산술 귀결)**는 문헌 정리를 담은 명시적 인터페이스(`*Input`, [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md) 참조)에 대한 **조건부** 정리입니다.

### 1. 푸리에 극값 $M$ 양면 경계 및 RH 큰 소수 간격 꼬리 상수 (`163 → 24`, 2차 모멘트 $\le 4.5395$)
- **상태**: **Layer 1: 무조건 ($M$) · Layer 2: `RiemannHypothesis` + `RHPrimeGapInput` 조건부**
- **경로**: [`lean/rh-prime-gap-tail/`](./lean/rh-prime-gap-tail/) ([`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md)) — 97모듈, 56,080 `nanoda_bin` decls (오류 0).
- **Layer 1 (무조건)**: `PrimeTail.M_two_sided` — $7.402109216 < M \le 7.44969616587 < 7.449696166$.
- **Layer 2 (조건부)**: P. L. Erdős–Harcos–Kharel–Maga–Mezei–Toroczkai (*Math. Ann.* 388, 2024, *"The sequence of prime gaps is graphic"*, 정리 1.8·1.9·2.3·§5 — 여기서 163은 그래프성 증명용 비최적 상수)의 영점합·표 입력 `RHPrimeGapInput` 하에서 모든 $x\ge 2, N>0$에 대해 $\sum_{x\le p_n\le 2x,\,d_n\ge N} d_n < 24x(\log x)^2/N$ (`uniform_tail`) 및 $\limsup \sum_{p_n\le X}d_n^2/(X\log^3 X) \le 4.5395$ (`second_moment_limsup`).

### 2. CMQR 푸리에 극값 시리즈 ($D(1/2), D(3), D(1/3), D(1/4)$)
- **상태**: **Layer 1: 무조건 ($D(k)$) · Layer 2: `*ExplicitInput` 조건부**
- **경로**: [`lean/cmqr-extremal-series/`](./lean/cmqr-extremal-series/) ([`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md)) — 84모듈(`half/` 46, `series/` 38), 52,551 / 52,271 / 52,866 `nanoda_bin` decls (오류 0).
- **Layer 1 (무조건)**: 전체 CMQR $L^1$ 공간에서 CMQR (2024, `arXiv:2404.08380`, 정리 5)의 4개 매개변수 양 끝을 모두 조임:
  - $0.6624 < D(1/2) < 0.664360599$ (`CMQR.D_half_two_sided`)
  - $0.886431 < D(3) < 0.886591$ (`CMQR.D_three_two_sided`, 폭 $0.000160$)
  - $0.605844 < D(1/3) < 0.609480801$ (`CMQR.D_third_two_sided`)
  - $0.568770 < D(1/4) < 0.572409190$ (`CMQR.D_quarter_two_sided`)
- **Layer 2 (조건부)**: `*ExplicitInput`이 CMQR 정리 3·6의 결론(`limsup ≤ D(k)`)을 직접 받으며, Lean 인증의 핵심은 Layer 1입니다.

### 3. 단순 영점 쌍상관 상수 $C_1$ 전역 쌍대 하계 개선
- **상태**: **Layer 1: 무조건 ($C_1$) · Layer 2: `RiemannHypothesis → MontgomeryInput` 조건부**
- **경로**: [`lean/pair-correlation-c1/`](./lean/pair-correlation-c1/) ([`REPORT.md`](./lean/pair-correlation-c1/REPORT.md)) — 232모듈, 60,296 `nanoda_bin` decls (오류 0).
- **Layer 1 (무조건)**: `PairCorrelation.C1_two_sided`($\frac{37187504835399}{28160000000000} \le C_1 < \frac{13208}{10000}$) 및 단일 방법 천장 `PairCorrelation.method_ceiling`($2-C_1 < 0.679420993062$). 프라이멀 상계는 Chirre–Gonçalves–de Laat (2020) 40차 증인과 Carneiro–Milinovich–Ramos (2023) 상단 `1.3208`에 대한 Kim의 Apache-2.0 형식화를 재사용했고, 신규 기여는 전역 쌍대 하계입니다.
- **Layer 2 (조건부)**: `PairCorrelation.RH_simple`이 `RiemannHypothesis → MontgomeryInput` 하에서 $m_1 \ge 2-C_1 > 0.6792$를 도출합니다.

### 4. 푸리에 극값 상수 $1/\mathcal{C}^+(4)$ 양면 정리 및 RH 짧은 구간 소수
- **상태**: **Layer 1: 무조건 ($1/\mathcal{C}^+(4)$) · Layer 2: `RiemannHypothesis` + `MalkoInput` + `FiniteData` 조건부**
- **경로**: [`lean/fourier-extremal-cplus4/`](./lean/fourier-extremal-cplus4/) ([`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md)) — 289모듈(`upper/` 83, `dual/` 206), 59,518 / 88,548 `nanoda_bin` decls (오류 0).
- **Layer 1 (무조건)**: `SplineGap.Dual.unconditionalTwoSided`($0.85104 < 1/\mathcal{C}^+(4) < 0.8510511196544499$, 전역 최적값을 폭 $1.112\times 10^{-5}$ 이내로 확정).
- **Layer 2 (조건부)**: 명시적 가설 하 `SplineGap.primeInterval` 연결.

### 5. 세제곱자유 정수 짧은 구간 정리 (Kumchev 외 정리 2–4)
- **상태**: **무조건 Lean 4 + `nanoda_bin` 완증 (외부 가설 0건)**
- **경로**: [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) ([`REPORT.md`](./lean/cubefree-short-intervals/REPORT.md)) — 148모듈, 52,293 / 47,482 `nanoda_bin` decls (오류 0).
- **내용**: 모든 $x\ge 2$ 필요충분조건 $C \ge (2^{1/7}\log 2)^{-1}$ (`cubefree_short_interval_iff`, 필요조건은 $x=2$에서 결정) 및 큰 $x$ 문턱 개선($\log x \ge 200 \Rightarrow C=1$, $\log x \ge 675 \Rightarrow C=1/2$, $\log x \ge 10^6 \Rightarrow C=33/100$; Kumchev 외 정리 4의 비최적 문턱 $2300, 75000$ 대비 개선).

### 6. Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1
- **상태**: **손증명 완료 (`REPORT.md`) · 부분 Lean 4 지원 (가중 용량 $c_w$는 Lean에 미정의)**
- **경로**: [`lean/pritsker-problem-1-4/`](./lean/pritsker-problem-1-4/) ([`REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md)) — 2모듈, 51,156 / 57,630 `nanoda_bin` decls (오류 0) + `verify_numeric.py`.
- **정확한 범위**: Pritsker 문제 1.4의 본체 증명은 `REPORT.md`의 **손증명**에 있습니다. Lean에는 가중 용량 $c_w$ 정의가 없으며(`V_w`는 자유 실수, `h_var`는 가설, `pritsker_jacobi_attainment`는 정의상 `rfl`), Lean은 대수적 끝점 환원·$u_*$ 존재·실수 조화 최대원리를 인증합니다.

---

## 4. `lsernau/grh-lean` 보조정리 개선 (무조건)

- **경로**: [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) ([`REPORT.md`](./lean/grh-lean-improvements/REPORT.md))

| 모듈 | 대상 정리 | 개선 내용 | `nanoda_bin` 선언 수 |
|---|---|---|---:|
| [`PositiveTypeBypass.lean`](./lean/grh-lean-improvements/PositiveTypeBypass.lean) | `PositiveType.card_mul_sum_det_eq_zero_le` | `AddChar`·유한 Fourier·`EuclideanSpace`·`TensorProduct` 의존성 제거. | 36,722 (오류 0) |
| [`FewTranslatesBypass.lean`](./lean/grh-lean-improvements/FewTranslatesBypass.lean) | `New.isSpread_of_second_moment` | 문턱값을 $\frac{1+\alpha+3\varepsilon}{2}$에서 $\varepsilon + \min\bigl(\sqrt{\alpha(1+\varepsilon)},\, \alpha + \sqrt{3\alpha\varepsilon}\bigr)$로 강화. | 35,726 (오류 0) |
| [`TwoStageGreedy.lean`](./lean/grh-lean-improvements/TwoStageGreedy.lean) | `FewTranslates.lean` 탐욕 덮개 단계 | 선도계수 `5/2 → 3/2` ($\delta=16\varepsilon$) 및 `5/2 → 1` (Poincaré 구간) 강화. | 36,060 (오류 0) |

---

## 검증 및 재현

18개 프로젝트 전부가 [`scripts/verify_all.py`](./scripts/verify_all.py)에 등록되어 있으며, [`.github/workflows/ci.yml`](./.github/workflows/ci.yml)에서 병렬 매트릭스로 빌드·공리 감사 후 검증 로그를 CI 산출물로 업로드합니다. (`lakefile.toml`은 현재 `Newman`을 기본 Lake 라이브러리로 노출하며, 나머지 17개 프로젝트는 모듈 이름 충돌 방지를 위해 `scripts/verify_all.py`로 격리 빌드합니다.)

```bash
# 1. 1,335개 Lean 소스 SHA-256 무결성 확인
sha256sum -c VERIFIED_CACHE.sha256   # macOS: shasum -a 256 -c VERIFIED_CACHE.sha256

# 2. Mathlib 캐시 받기
lake exe cache get

# 3. 정적 보안 스캔 (sorry/axiom/native_decide 등 0건 확인)
sh scripts/static_scan.sh

# 4. 선택한 프로젝트 검증 (의존성 자동 해석 + #print axioms 확인)
python3 scripts/verify_all.py newman mr2016
# 또는 18개 프로젝트 전체 검증:
sh scripts/verify_all.sh

# 5. Pritsker 문제 1.4 정확한 유리수 구간 검산
python3 -I -O lean/pritsker-problem-1-4/verify_numeric.py
```

---

## 라이선스

자체 작성 Lean 4 코드와 스크립트는 **MIT 라이선스**([`LICENSE`](./LICENSE))로 공개되며, 외부 오픈소스(SALT, PNT+, Kim, `lsernau/grh-lean`)를 활용한 모듈은 원 저장소의 MIT / Apache-2.0 고지를 유지합니다.
