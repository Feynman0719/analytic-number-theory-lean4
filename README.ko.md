# Lean 4 해석적 정수론 형식화 아카이브

[![Verify Lean 4 Proofs](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#라이선스)

[English README](./README.md) · [**`Statements.lean`** (Mathlib만으로 읽는 정의·진술 모음)](./Statements.lean) · [조건부 인터페이스 감사](./INTERFACE_AUDIT.md)

해석적 정수론의 핵심 정리 4종 — **Matomäki–Radziwiłł (2016) 정리 1**, **Newman 추측 ($\Lambda \ge 0$)**, **Levinson $\kappa > 1/3$ 정리**, **Ingham 영점 밀도 정리** — 의 Lean 4 형식화입니다. 모두 **외부 문헌 가설이 없는 무조건 정리**이며 표준 3대 공리(`propext`, `Classical.choice`, `Quot.sound`)만 사용합니다.

| 정리 | 핵심 Lean 선언 | 진술 요약 | Lean 줄 수 | 경로 |
|---|---|---|---:|---|
| **Matomäki–Radziwiłł (2016, *Annals*) 정리 1** | `MR2016.theorem_1` | $\exists C>1\ \forall f, X, h, \delta:\ \lvert\lbrace x \in [X,2X] : D(x) > \delta + 20000\frac{\log\log h}{\log h}\rbrace \rvert \le CX\bigl(\frac{(\log h)^{1/3}}{\delta^2 h^{\delta/25}} + \frac{1}{\delta^2(\log X)^{1/50}}\bigr)$ | 12,858 | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| **Newman 추측 $\Lambda \ge 0$** (Rodgers–Tao 2020 / Dobner 2020) | `Newman.realZeroTimes_nonnegative`, `Newman.infinitely_many_nonreal_zeros` | 모든 $t < 0$에서 $H(t, z)$는 무한히 많은 비실근을 가짐(ODE 없는 증명; 2026-12 기준 Mathlib/PNT+/SALT 내 선행 형식화 미확인) | 2,759 | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| **Levinson $\kappa > 1/3$** (Young 2010) | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (중복도 포함, Young 이동 모멘트) | 11,001 | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| **Ingham 영점 밀도** | `control_ingham_density` | $\frac{1}{2} \le \sigma \le 1, T \ge 2$에서 $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)}(\log T)^5$ ($\zeta(\frac{1}{2}+it)$ 4차 모멘트 포함) | 8,617 | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |

> **검토 및 작업 방식 고지**: **AI 보조 형식화 워크플로우**(Lean 4.36.0 + Mathlib `fc4f59e5` + 로컬 `lean4export`/`nanoda_bin v0.4.32` 교차 검증)로 작성했습니다. 증명은 Lean 커널이 확인했지만, **진술과 문헌 인터페이스가 원 논문과 정확히 일치하는지는 아직 사람 전문가가 검토하지 않았습니다** — 이슈와 검토를 환영합니다. 이 저장소의 어떤 항목도 리만 가설(RH)의 증명을 주장하지 않습니다.

---

## 외부 코드 출처 표기

| 프로젝트 | 참조·활용한 외부 저장소 | 활용 범위 |
|---|---|---|
| `short-interval-primes` | **SALT** (`jyh/salt`) & **PNT+** (`PrimeNumberTheoremAnd`) | 공개 선언 481개 중 462개가 SALT의 VK 무영점 영역 및 PNT+ 보조 모듈 기반. |
| `ingham-zero-density` | **PNT+** (`PrimeNumberTheoremAnd`) | 일부 명시공식·해석 보조정리 활용. |
| `pair-correlation-c1` | **Cheolmin Kim** (`cheolminkimresearch86/ep1-upper-bound`, `ep1-lower-bound`, Apache-2.0) | **Chirre–Gonçalves–de Laat (2020)** 40차 프라이멀 증인(**Carneiro–Milinovich–Ramos 2023** 상단 `1.3208`)에 대한 Kim의 Lean 4 형식화와 주기 측도 근사 프레임워크 재사용(Apache-2.0 `LICENSE`/`NOTICE`는 [`notices/`](./lean/pair-correlation-c1/notices/)에 보존). |
| `grh-lean-improvements` | **`lsernau/grh-lean`** (Apache-2.0) | 상위 저장소 내부 보조정리 인터페이스를 겨냥한 독립 대체·상수 강화. |

---

## 추가 무조건 형식화 (외부 문헌 가설 0건)

| 프로젝트 | 핵심 선언 | 요약 | Lean 줄 수 | 경로 |
|---|---|---|---:|---|
| **짧은 구간 소수 정리 ($\theta > 5/8$)** | `control_ingham_short_primes` | $\psi(x+x^\theta)-\psi(x) \sim x^\theta$ 및 $p_{n+1}-p_n \ll_\varepsilon p_n^{5/8+\varepsilon}$ *(대부분 SALT + PNT+ 기반)*. | 21,815 | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| **세제곱자유 정수 짧은 구간** | `Cubefree.cubefree_short_interval_iff`, `one_from_200`, `half_from_675` | $x\ge 2$ 필요충분 문턱 $C\ge (2^{1/7}\log 2)^{-1}$($x=2$에서 결정); 큰 $x$ 문턱 $\log x \ge 200, 675$ (Kumchev 외 정리 4의 비최적 $2300, 75000$ 개선). | 7,020 | [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) |
| **해석적 반례 형식화** | `RMap.f2_zero`, `B2.continuous_beurling_counterexample`, `RLang.continuous_beurling_weil_witness` | 홀수 함수방정식 급수 $f_{\kappa_-}$의 $\operatorname{Re}\rho>2$ 영점, 연속 양 Beurling 소수 측도($\rho=3/4$), 음수 Weil 증인 $Q_{B2.F}(g)=-9/4096<0$. | 1,612 | [`lean/rmap-barriers/`](./lean/rmap-barriers/) |
| **`grh-lean` 보조정리 개선** | `PositiveType.card_mul_sum_det_eq_zero_le`, `New.isSpread_tight_of_second_moment`, `New.exists_few_two_stage_master` | 유한 Fourier/`AddChar` 의존성 제거 및 탐욕 덮개 상수 `5/2 → 3/2` (Poincaré 구간 `5/2 → 1`) 강화. | 458 | [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) |

---

## 푸리에 극값 상수 및 정량 개선

아래 각 행은 **무조건 부분**(1차원 푸리에 극값 경계, 외부 가설 0건)과 **문헌 가정에 기댄 부분**(명시적 Lean 가설 구조체, [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md) 대조)으로 분리되어 있습니다.

| 대상 | 기존 문헌 기준 | 커널 인증 경계 (무조건 부분) | 조건부 산술 연결 | 줄 수 | 보고서 |
|---|---|---|---|---:|---|
| **RH 큰 소수 간격 꼬리 & 2차 모멘트** | 상수 `163` (Erdős–Harcos–Kharel–Maga–Mezei–Toroczkai, *Math. Ann.* 388, 2024, 정리 1.8 — 비최적 상수) | $7.402109216 < M \le 7.44969616587$ | `RH` + `RHPrimeGapInput` 하: 모든 $x\ge 2, N>0$ 꼬리 상수 `< 24`; 2차 모멘트 $\le 4.5395$ | 4,862 | [`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md) |
| **CMQR 극값 상수 ($k=1/2, 3, 1/3, 1/4$)** | CMQR (2024, `arXiv:2404.08380`, 정리 5) | $D(1/2) \in (0.6624, 0.664361)$, $D(3) \in (0.886431, 0.886591)$, $D(1/3) \in (0.605844, 0.609481)$, $D(1/4) \in (0.568770, 0.572409)$ | `*ExplicitInput`(CMQR 정리 3·6의 `limsup ≤ D(k)` 직접 수용) 하 GRH 비잉여·AP 최소 소수 상계 | 4,126 | [`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md) |
| **단순 영점 쌍상관 $C_1$** | 상계 `< 1.3208` (CGL 2020 / CMR 2023, Kim 형식화) | $\frac{37187504835399}{28160000000000} \le C_1 < \frac{13208}{10000}$ (신규 전역 쌍대 하계; $2-C_1 < 0.679421$) | `RH → MontgomeryInput` 하: $m_1 \ge 2 - C_1 > 0.6792$ | 9,861 | [`REPORT.md`](./lean/pair-correlation-c1/REPORT.md) |
| **CMS 소수 구간 상수 $1/\mathcal{C}^+(4)$** | 상계 `0.851051124` (Malko 2026) | $0.85104 < 1/\mathcal{C}^+(4) < 0.8510511196544499$ (전역 최적값을 폭 $1.11\times 10^{-5}$ 이내로 확정) | `RH` + `MalkoInput` + `FiniteData` 하: $x\ge 4$ 소수 구간 | 63,354 | [`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md) |

### 손증명 + 부분 Lean 지원
- **Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1** ([`lean/pritsker-problem-1-4/REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md)): 본체 증명은 `REPORT.md`의 **손증명**에 있습니다. 가중 용량 $c_w$는 Lean에 미정의(`V_w`는 자유 실수, `h_var`는 가설, `pritsker_jacobi_attainment`는 정의상 `rfl`)이며, Lean은 대수적 환원·$u_*$ 존재·실수 조화 최대원리를 인증합니다.

---

## 진행 중 (Work in Progress)
- **Conrey–PRZZ Stage 1** ([`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/), 331줄): 부호 이동 섬유 분해, 등차수열 Poisson 합, AFE 이동 재합산 (`Stage1`).

---

## 검증 및 재현

18개 프로젝트 전부가 [`scripts/verify_all.py`](./scripts/verify_all.py)에 등록되어 있으며, [`.github/workflows/ci.yml`](./.github/workflows/ci.yml)에서 5개 병렬 매트릭스 잡(`set -euo pipefail`)으로 빌드·공리 감사 후 전체 로그를 CI 산출물로 업로드합니다. (`lakefile.toml`은 현재 `Newman`을 Lake 라이브러리로 노출하며, 전체 18개 프로젝트는 `scripts/verify_all.py`로 격리 빌드합니다.)

```bash
# 1. 1,335개 Lean 소스 SHA-256 무결성 확인
sha256sum -c VERIFIED_CACHE.sha256   # macOS: shasum -a 256 -c VERIFIED_CACHE.sha256

# 2. Mathlib 캐시 받기 (Lean 4.36.0)
lake exe cache get

# 3. 정적 보안 스캔 (sorry/axiom/native_decide 등 0건 확인)
sh scripts/static_scan.sh

# 4. 선택한 프로젝트 빌드 및 #print axioms 검사 (의존성 자동 해석)
python3 scripts/verify_all.py newman mr2016
# 또는 18개 프로젝트 전체:
sh scripts/verify_all.sh
```

---

## 라이선스

자체 작성 Lean 4 코드와 스크립트는 **MIT 라이선스**([`LICENSE`](./LICENSE))로 공개되며, 외부 오픈소스(SALT, PNT+, Cheolmin Kim, `lsernau/grh-lean`)를 활용한 모듈은 원 저장소의 MIT / Apache-2.0 고지를 유지합니다.
