# Lean 4 해석적 정수론 형식화 아카이브

[![Verify Lean 4 Proofs](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#라이선스)

[English README](./README.md) · [**`Statements.lean`** (Mathlib만으로 읽는 정의·진술 모음)](./Statements.lean) · [조건부 인터페이스 감사](./INTERFACE_AUDIT.md)

해석적 정수론의 핵심 정리 4종 — **Matomäki–Radziwiłł (2016) 정리 1**, **Newman 추측 ($\Lambda \ge 0$)**, **Levinson $\kappa > 1/3$ 정리**, **Ingham 영점 밀도 정리** — 의 Lean 4 형식화입니다. 모두 **외부 문헌 가설이 없는 무조건 정리**이며 표준 3대 공리(`propext`, `Classical.choice`, `Quot.sound`)만 사용합니다.

| 정리 | 핵심 Lean 선언 | 진술 요약 | 경로 |
|---|---|---|---|
| **Matomäki–Radziwiłł (2016, *Annals*) 정리 1** | `MR2016.theorem_1` | 유계 곱셈적 함수의 짧은 구간 평균에 대한 정수 예외점 개수의 정량 상계. | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| **Newman 추측 $\Lambda \ge 0$** (Rodgers–Tao 2020 / Dobner 2021) | `Newman.realZeroTimes_nonnegative`, `Newman.infinitely_many_nonreal_zeros` | 모든 $t < 0$에서 $H(t, z)$는 무한히 많은 비실근을 가짐(ODE 없는 증명; 2026-12 기준 Mathlib/PNT+/SALT 내 선행 형식화 미확인) | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| **Levinson $\kappa > 1/3$** (Young 2010) | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (중복도 포함, Young 이동 모멘트) | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| **Ingham 영점 밀도** | `control_ingham_density` | $\frac{1}{2} \le \sigma \le 1, T \ge 2$에서 $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)}(\log T)^5$ ($\zeta(\frac{1}{2}+it)$ 4차 모멘트 포함) | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |

> **검토 및 작업 방식 고지**: **AI 보조 형식화 워크플로우**(Lean 4.36.0 + Mathlib `fc4f59e5` + 로컬 `lean4export`/`nanoda_bin v0.4.32` 교차 검증)로 작성했습니다. 증명은 Lean 커널이 확인했지만, **진술과 문헌 인터페이스가 원 논문과 정확히 일치하는지는 아직 사람 전문가가 검토하지 않았습니다** — 이슈와 검토를 환영합니다. 이 저장소의 어떤 항목도 리만 가설(RH)의 증명을 주장하지 않습니다.

---

## 빠른 검증

[Elan](https://lean-lang.org/install/)과 Python 3을 설치한 뒤 저장소 루트에서 실행합니다.

```sh
lake exe cache get
python3 scripts/verify_all.py newman
```

Newman을 빌드하고 대표 선언 네 개의 공리를 검사합니다. 독립 커널과 전체 빌드는 [검증 및 재현](#검증-및-재현)을 참고하세요.

---

## 외부 코드 출처 표기

| 프로젝트 | 참조·활용한 외부 저장소 | 활용 범위 |
|---|---|---|
| `short-interval-primes` | **SALT** (`jyh/salt`) & **PNT+** (`PrimeNumberTheoremAnd`) | 공개 선언 481개 중 462개가 SALT의 VK 무영점 영역 및 PNT+ 보조 모듈 기반. |
| `ingham-zero-density` | **PNT+** (`PrimeNumberTheoremAnd`) | 일부 명시공식·해석 보조정리 활용. |
| `pair-correlation-c1` | **Cheolmin Kim** (`cheolminkimresearch86/ep1-upper-bound`, `ep1-lower-bound`, Apache-2.0) | **Chirre–Gonçalves–de Laat (2020)** 40차 프라이멀 증인(**Carneiro–Milinovich–Ramos 2023** 상단 `1.3208`)에 대한 Kim의 Lean 4 형식화와 주기 측도 근사 프레임워크 재사용(Apache-2.0 `LICENSE`/`NOTICE`는 [`notices/`](./lean/pair-correlation-c1/notices/)에 보존). |
| `grh-lean-improvements` | **`lsernau/grh-lean`** (Apache-2.0) | 상위 저장소 내부 보조정리 인터페이스를 겨냥한 독립 대체·상수 강화. |
| `ext1-bq-dedekind-zero-free` | **`AxiomMath/DedekindZetaZeroFree`** (`15f9d0d3`) | `PATCH.diff` (128개 파일) 적용으로 척도 매개변수를 재조정해 `31/32`를 `1162199/1200000`으로 개선. |

---

## 추가 무조건 형식화 (외부 문헌 가설 0건)

| 프로젝트 | 핵심 선언 | 요약 | Lean 줄 수 | 경로 |
|---|---|---|---:|---|
| **짧은 구간 소수 정리 ($\theta > 5/8$)** | `control_ingham_short_primes` | $\psi(x+x^\theta)-\psi(x) \sim x^\theta$ 및 $p_{n+1}-p_n \ll_\varepsilon p_n^{5/8+\varepsilon}$ *(대부분 SALT + PNT+ 기반)*. | 21,815 | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| **세제곱자유 정수 짧은 구간** | `Cubefree.cubefree_short_interval_iff`, `one_from_200`, `half_from_675` | $x\ge 2$ 필요충분 문턱 $C\ge (2^{1/7}\log 2)^{-1}$($x=2$에서 결정); 큰 $x$ 문턱 $\log x \ge 200, 675$ (Kumchev 외 정리 4의 비최적 $2300, 75000$ 개선). | 7,020 | [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) |
| **해석적 반례 형식화** | `RMap.f2_zero`, `B2.continuous_beurling_counterexample`, `RLang.continuous_beurling_weil_witness` | 홀수 함수방정식 급수 $f_{\kappa_-}$의 $\Re \rho>2$ 영점, 연속 양 Beurling 소수 측도($\rho=3/4$), 음수 Weil 증인 $Q_{B2.F}(g)=-9/4096<0$. | 1,612 | [`lean/rmap-barriers/`](./lean/rmap-barriers/) |
| **`grh-lean` 보조정리 개선** | `PositiveTypeBypass.card_mul_sum_det_eq_zero_le`, `FewTranslatesBypass.isSpread_tight_of_second_moment`, `FewTranslatesBypass.IsTightSpread.exists_few_two_stage_master` | 유한 Fourier/`AddChar` 의존성 제거 및 탐욕 덮개 상수 `5/2 → 3/2` (Poincaré 구간 `5/2 → 1`) 강화. | 458 | [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) |
| **Dedekind $\zeta_K(s)$ 무영점 영역 (`EXT-1-BQ`)** | `DedekindZetaZeroFree.main` | 모든 수체 $K$에서 $\Re s > 1162199/1200000$ ($s \ne 1$) $\zeta_K(s) \ne 0$ 무조건 인증. Cureton–Thorner `31/32` Lean 기준선 대비 `301/1200000` 개선 (`nanoda_bin` 210,363선언 오류 0; 문헌 최선은 아님 — Boyang Hu `hexagon:2610.00216v2` `7/8` [Lean 미재검증] 및 Liu `arXiv:2610.26835v2` `≈ 0.874887` [미형식화]). | 패치 (128파일) | [`lean/ext1-bq-dedekind-zero-free/`](./lean/ext1-bq-dedekind-zero-free/) |
| **이차 twist 영점 밀도 (경로 A)** | `QuadTwistFinal.card_bad_quadTwist_le` | 모든 $N\ge1$, $a \bmod N$에 균등하게 홀수 squarefree $1 < d \le X$의 twist 영점 개수 상계 $O_{N,H,h,\eta}(X^{1-h/(3-2h)+\eta})$ 무조건 완증 (`nanoda_bin` 69,308선언 오류 0; `grh-lean` `1-h/18`·`d≡7(8)` 대비 개선·일반화, 문헌 최선 HB 1995 `1-4h/(3-2h)+ε` 아님). | 2,269 | [`lean/quadratic-twist-density/`](./lean/quadratic-twist-density/) |
| **무영점 twist 소수 & 일측 판정 정리** | `QuadTwistPrimeExist.exists_prime_quadTwist_ne_zero`, `OneSided.LFunction_ne_zero_of_primeRemainder_le` | `#52` 가역류 내 무영점 소수 $d > 2$ 존재성 무조건 완증(`76,242`선언); `#56` **조건부 환원**(명시 가설 `hbound`: 류 $a$의 모든 소수 $d > 2$에서 $R_q(d,x) \le x^{\beta-1}$) $\Rightarrow L(\rho,\psi)\ne 0$ (`76,622`선언; `8∣q`, `d≡7(8)` 제한 제거). | 894 | [`lean/one-sided-criterion/`](./lean/one-sided-criterion/) |
| **Kronecker 극한 · Chowla–Selberg 공식** | `KroneckerLimit.kronecker_first_limit`, `KroneckerClass.ImaginaryDiscriminant.kronecker_class_limit`, `ChowlaSelberg.chowla_selberg` | 모든 음의 기본 판별식 $\Delta=-D$에 대한 Kronecker 제1극한 공식, $\zeta_K=\zeta\cdot L(\cdot,\chi_\Delta)$, Dirichlet 유수 공식, Lerch 공식($0 < a \le 1$) 및 Chowla–Selberg 공식 무조건 완증 (`74,787`선언; $\tau_c$는 `RepresentsClasses`로 존재 양화). | 2,648 | [`lean/chowla-selberg-kronecker/`](./lean/chowla-selberg-kronecker/) |
| **이데알 제타 상계 · 유한 대표계 질량 모델** | `SiegelMass.lintegral_le_idealZeta_mul`, `lintegral_gauss_sum_le_idealZeta`, `classSum_card_norm_one_eq_mass` | 임의 가환환 이데알 제타 층화 상계, 유한체 계수측도 가우스 합 상계, 명시적 대표계 가정(`upper_unique`, `lower_unique`, `closed`, `exhaust`) 아래 질량–노름 1 귀납 (`34,244`선언; 유한·추상 모델, `grh-lean` 아델 정리 비대체). | 583 | [`lean/siegel-mass-finite-model/`](./lean/siegel-mass-finite-model/) |
| **$p$-진 Haar 도체 층화 가우스 적분** | `PadicMass.lintegral_padic_gauss_le_idealZeta`, `PadicMass.lintegral_padic_gauss_le` | 홀수 소수 $p$, $\mu>0$, $n\ge2(\mu+1)$에서 $\mathbb{Q}_p$/$\mathbb{Z}_p$ Haar 측도·도체 $p^k\mathbb{Z}_p$ 층화 및 `#57` 직접 호출로 $\int_{\mathbb{Q}_p} \lVert\int_{\mathbb{Z}_p^n} \psi(b\sum w_i^2)\,dw\rVert\,d\nu(b) \le (1-p^{-\mu})^{-1}$ 완증 (`38,383`선언; 단일 소수 국소 모델). | 512 | [`lean/padic-ideal-zeta-gauss/`](./lean/padic-ideal-zeta-gauss/) |
| **계수 9 홀수 유니모듈 두 대표 질량 귀납** | `GenusNine.genus_nine_mass_identity`, `GenusNine.upper_same_genus`, `standard_aut_card`, `mixed_aut_card` | `#57` 직접 호출·`CartanMatrix.E 8`·모든 $\mathbb{Z}_p,\mathbb{R}$ 국소 동치·`#O(I_n)=2^n n!`을 증명해 `18/#O(I_9)+2/#O(E_8⊕I_1)=1/#O(I_8)+1/#O(E_8)` 무가정 완증 (`23,399`선언; 제3 전역류 부재 분류 미포함). | 507 | [`lean/genus-nine-mass/`](./lean/genus-nine-mass/) |

---

## 푸리에 극값 상수 및 정량 개선

아래 각 행은 **무조건 부분**(1차원 푸리에 극값 경계, 외부 가설 0건)과 **문헌 가정에 기댄 부분**(명시적 Lean 가설 구조체, [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md) 대조)으로 분리되어 있습니다.

| 대상 | 기존 문헌 기준 | 커널 인증 경계 (무조건 부분) | 조건부 산술 연결 | 줄 수 | 보고서 |
|---|---|---|---|---:|---|
| **RH 큰 소수 간격 꼬리 & 2차 모멘트** | 상수 `163` (Erdős–Harcos–Kharel–Maga–Mezei–Toroczkai, *Math. Ann.* 388, 2024, 정리 1.8 — 비최적 상수) | $7.402109216 < M \le 7.44969616587$ | `RH` + `RHPrimeGapInput` 하: 모든 $x\ge 2, N>0$ 꼬리 상수 `< 24`; 2차 모멘트 $\le 4.5395$ | 4,862 | [`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md) |
| **CMQR 극값 상수 ($k=1/2, 3, 1/3, 1/4$)** | CMQR (2024, `arXiv:2404.08380`, 정리 5) | $D(1/2) \in (0.6624, 0.664361)$, $D(3) \in (0.886431, 0.886591)$, $D(1/3) \in (0.605844, 0.609481)$, $D(1/4) \in (0.568770, 0.572409190)$ | `*ExplicitInput`(CMQR 정리 3·6의 `limsup ≤ D(k)` 직접 수용) 하 GRH 비잉여·AP 최소 소수 상계 | 4,126 | [`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md) |
| **단순 영점 쌍상관 $C_1$** | 상계 `< 1.3208` (CGL 2020 / CMR 2023, Kim 형식화) | $\frac{37187504835399}{28160000000000} \le C_1 < \frac{13208}{10000}$ (신규 전역 쌍대 하계; $2-C_1 < 0.679421$) | `RH → MontgomeryInput` 하: $m_1 \ge 2 - C_1 > 0.6792$ | 9,861 | [`REPORT.md`](./lean/pair-correlation-c1/REPORT.md) |
| **CMS 소수 구간 상수 $1/\mathcal{C}^+(4)$** | 상계 `0.851051124` (Malko 2026) | $0.85104 < 1/\mathcal{C}^+(4) < 0.8510511196544499$ (전역 최적값을 폭 $1.112\times 10^{-5}$ 이내로 확정) | `RH` + `MalkoInput` + `FiniteData` 하: $x\ge 4$ 소수 구간 | 63,354 | [`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md) |

### 손증명 + 부분 Lean 지원
- **Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1** ([`lean/pritsker-problem-1-4/REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md)): 본체 증명은 `REPORT.md`의 **손증명**에 있습니다. 가중 용량 $c_w$는 Lean에 미정의(`V_w`는 자유 실수, `h_var`는 가설, `pritsker_jacobi_attainment`는 정의상 `rfl`)이며, Lean은 대수적 환원·$u_{\ast}$ 존재·실수 조화 최대원리를 인증합니다.

---

## 진행 중 (Work in Progress)
- **Conrey–PRZZ Stage 1** ([`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/), 331줄): 부호 이동 섬유 분해, 등차수열 Poisson 합, AFE 이동 재합산 (`Stage1`).

---

## 검증 및 재현

[검증 스크립트](./scripts/verify_all.py)는 등록된 대상 18개를 격리된 경로에서 빌드하고 각 대표 정리의 공리를 검사합니다. GitHub Actions는 7개 매트릭스 잡을 최대 3개씩 실행합니다. 루트 Lake 라이브러리는 Newman을 제공하며, CI에서 Mathlib만 가져오는 진술 모음도 컴파일합니다.

```sh
# macOS에서는 shasum -a 256 -c VERIFIED_CACHE.sha256
sha256sum -c VERIFIED_CACHE.sha256
lake exe cache get
sh scripts/verify_all.sh
```

`python3 scripts/verify_all.py mr2016`은 MR2016과 그 의존 대상을 빌드합니다. 반복 실행은 소스·의존 대상의 해시와 고정 환경이 일치할 때 빌드 결과를 재사용합니다. 소스 해시 목록은 `Statements.lean`과 보관용 소스 복사본을 포함한 Lean 파일 1,336개를 담습니다.

### 독립 커널 재현

Rust 도구를 설치하고 Mathlib 캐시를 받은 뒤 저장소 루트에서 실행합니다.

```sh
cargo install --locked --git https://github.com/ammkrn/nanoda_lib \
  --rev 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 --bin nanoda_bin
sh scripts/verify_newman.sh
```

이 명령은 저장소 도구로 고정된 `lean4export`를 빌드하고 `Audit.lean`의 Newman 선언 90개를 내보낸 뒤 `nanoda_bin` 0.4.32의 엄격 공리 검사를 실행합니다. 출력한 `.lake/newman-kernel.*` 경로에 증명 객체, 선언 목록, 설정, 로그와 SHA-256 체크섬을 남깁니다. CI의 classical-core 잡은 이 재현을 실행하고 로그와 체크섬을 올립니다. 기존 보고서의 검사 건수는 당시 독립 검증 기록이며 기존 영수증에는 공개 체크아웃 밖에 있는 증명 객체나 로그도 포함됩니다. 새 실행의 무결성은 그 실행의 체크섬으로 확인합니다.

---

## 라이선스

자체 작성 Lean 4 코드와 스크립트는 **MIT 라이선스**([`LICENSE`](./LICENSE))로 공개되며, 외부 오픈소스(SALT, PNT+, Cheolmin Kim, `lsernau/grh-lean`)를 활용한 모듈은 원 저장소의 MIT / Apache-2.0 고지를 유지합니다.
