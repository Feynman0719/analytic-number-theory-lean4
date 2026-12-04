# Lean 4 + `nanoda_bin` 해석적 정수론 문제별 아카이브

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![nanoda_bin](https://img.shields.io/badge/Kernel%20Cross--Check-nanoda__bin%20v0.4.32-brightgreen.svg)](https://github.com/ammkrn/nanoda_lib)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-success.svg)](#검증-기준-및-재현)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#라이선스)

[English README](./README.md) · [Pritsker 문제 1.4 보고서](./lean/pritsker-problem-1-4/REPORT.md) · [RH 장벽 지도](./rh-barrier-map/OVERVIEW.md)

이 저장소는 해석적 정수론의 Lean 4 형식화, 기존 형식화 개선, 그리고 장애물 분석을 **문제별·검증 상태별(A/B/C/D)**로 정리한 아카이브입니다. 모든 Lean 모듈은 **Lean 4.36.0** · **Mathlib** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) 환경에서 `-DwarningAsError=true`로 컴파일되며, **`sorry` 0건**, **사용자 공리 0건**, 표준 3대 공리 `[propext, Classical.choice, Quot.sound]`만 사용하고 `lean4export` + `nanoda_bin v0.4.32` 엄격 모드로 독립 교차 검증했습니다.

> **검증 범위 명시**: 아래 각 카테고리는 **무조건 기계 검증 정리**(미형식화 문헌 가설 0건), **조건부 Lean 환원 + 손증명 해석 입력**, **정확한 유리수 구간 검증**, 그리고 **비형식 손증명/수치 장벽 분석**을 엄격히 구분합니다. 이 저장소의 어떤 항목도 리만 가설(RH)의 증명을 주장하지 않습니다.

---

## A. 새 증명 및 정량 개선

### 1. RH 큰 소수 간격 꼬리 상수 (`163 → 24`), 2차 모멘트 ($\le 4.5395$), 및 푸리에 극값 $M$ 양면 정리
- **상태**: **100% 무조건 Lean 4 + `nanoda_bin` 양면 완증($M$ 외부 가정 0건) + RH 조건부 소수 간격 꼬리·2차 모멘트 연결(명시적 `RHPrimeGapInput`) · 출판 우선성 미확정**
- **경로**: [`lean/rh-prime-gap-tail/`](./lean/rh-prime-gap-tail/) ([`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md))
- **수학적 명제**:
  - **무조건 양면 푸리에 극값 정리** (`PrimeTail.M_two_sided`): $b=(\log 2)/2$, $F_W(t)=\int_{\mathbb R} W(u)e^{-itu}\,du$에 대해 전체 허용 공간(`PrimeTail.Admissible`, 지지·짝성 제한 없음)에서
    $$7.402109216 \;<\; M \;\le\; 7.44969616587 \;<\; 7.449696166.$$
  - **RH 조건부 큰 소수 간격 꼬리 상수** (`PrimeTail.uniform_tail`): `RiemannHypothesis` 및 명시적 `RHPrimeGapInput` 하에서 모든 실수 $x\ge 2, N>0$에 대해
    $$\sum_{\substack{x\le p_n\le 2x\\ d_n\ge N}} d_n \;<\; \frac{24\,x(\log x)^2}{N}$$
    (Erdős 등 2023 *Math. Ann.* 정리 1.8 상수 **163 → 24, 85.3% 개선**; $2\le x\le 10^4$ 유한 소수 사슬 Lean 완증 + $(x/y)^2$ Haar 치환 $u=\log(y/x)$).
  - **RH 조건부 2차 모멘트** (`PrimeTail.second_moment_limsup`): $\limsup_{X\to\infty}\frac{1}{X(\log X)^3}\sum_{p_n\le X} d_n^2 \le 4.5395 < 4.54$.
- **Lean 4 + `nanoda_bin` 인증 범위**:
  - **97개 Lean 4 모듈**(`src/`) `-DwarningAsError=true -DautoImplicit=false` 컴파일, 금지 구문 0건, 표준 3대 공리 전용, **56,080 decls, `nanoda_bin` 오류 0** (311공개정리).

### 2. GRH 최소 비잉여·등차수열 최소 소수 CMQR 푸리에 극값 시리즈 양면 신기록
- **상태**: **100% 무조건 Lean 4 + `nanoda_bin` 양면 완증($D(k)$ 외부 가정 0건) + GRH 조건부 산술 연결(명시적 인터페이스) · 출판 우선성 미확정**
- **경로**: [`lean/cmqr-extremal-series/`](./lean/cmqr-extremal-series/) ([`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md))
- **수학적 명제**:
  - **무조건 양면 부등식**: 전체 CMQR $L^1$ 공간(`CMQR.Admissible`, 지지·짝성 제한 없음)에서 Carneiro–Milinovich–Quesada-Herrera–Ramos (2024, `arXiv:2404.08380`, 정리 5)의 **프라이멀·쌍대 양 끝을 4개 매개변수 모두 동시 개선**:
    - **위수 3 비잉여 ($k=1/2$, `CMQR.D_half_two_sided`)**: $0.6624 < D(1/2) < 0.664360599$ (폭 $0.001961$; 프라이멀 $-0.006270$·쌍대 $+0.002277$).
    - **등차수열 최소 소수 ($k=3$, `CMQR.D_three_two_sided`)**: $0.886431 < D(3) < 0.886591$ (폭 **$0.000160$**; 프라이멀 $-0.002030$·쌍대 $+0.000451$).
    - **위수 4·5 비잉여 ($k=1/3, 1/4$, `CMQR.D_third_two_sided`, `CMQR.D_quarter_two_sided`)**: $0.605844 < D(1/3) < 0.609480801$, $0.568770 < D(1/4) < 0.572409190$.
  - **GRH 조건부 산술 귀결** (`CMQR.cubicNonresidue`, `CMQR.leastPrimeSeries`, `CMQR.quarticNonresidue`, `CMQR.quinticNonresidue`): 명시적 인터페이스(`GRHExplicitInput`, `APExplicitInput`, `Order4ExplicitInput`, `Order5ExplicitInput`) 하에서 위수 3·4·5 최소 비잉여 $\limsup n_\chi/(\log q)^2 < 0.664360599,\ 0.609480801,\ 0.572409190$ 및 등차수열 최소 소수 $\limsup p(a,q)/(\varphi(q)\log q)^2 < 0.886591$.
- **Lean 4 + `nanoda_bin` 인증 범위**:
  - **84개 Lean 4 모듈**(`half/` 46개, `series/` 38개) `-DwarningAsError=true -DautoImplicit=false` 컴파일, 금지 구문 0건, 표준 3대 공리 전용.
  - `half/` (**52,551 / 52,271 decls, `nanoda_bin` 오류 0**, 143공개정리), `series/` (**52,866 decls, `nanoda_bin` 오류 0**, 146공개정리).

### 3. RH 단순 영점 쌍상관 상수 $C_1$ 전역 쌍대 하계 개선 및 양면 정리
- **상태**: **100% 무조건 Lean 4 + `nanoda_bin` 양면 완증($C_1$ 외부 가정 0건) + RH 조건부 연결(명시적 `MontgomeryInput`) · 출판 우선성 미확정**
- **경로**: [`lean/pair-correlation-c1/`](./lean/pair-correlation-c1/) ([`REPORT.md`](./lean/pair-correlation-c1/REPORT.md))
- **수학적 명제**:
  - **무조건 양면 부등식** (`PairCorrelation.C1_two_sided`): 전체 허용 공간 $\mathcal{A}_1$ (`W10EPDensity.Admissible`, 추가 평활성·지지 가정 없음)에서
    $$\frac{37187504835399}{28160000000000} \;\le\; C_1 \;<\; \frac{13208}{10000} \qquad (1.3205790069\ldots \le C_1 < 1.3208).$$
    기존 Kim 전역 쌍대 하계(`1.3200964896831`) 대비 $+0.000482517$ 개선해 양면 폭을 **68.6% 축소**($<0.0002210$)했고, 단일 EP1 방법의 천장 `PairCorrelation.method_ceiling` ($2-C_1 < 0.679420993062$)을 무조건 완증.
  - **RH 조건부 연결** (`PairCorrelation.RH_simple`): 실제 `riemannZeta` 영점 중복도 기반 $2N(T)-N^*(T)\le N_s(T)$ 및 명시적 `MontgomeryInput` 하 $m_1 \ge 2-C_1 > 0.6792$ 완증.
- **Lean 4 + `nanoda_bin` 인증 범위**:
  - **232개 Lean 4 모듈**(`src/`) `-DwarningAsError=true -DautoImplicit=false` 컴파일, 금지 구문 0건, 표준 3대 공리 전용, **60,296 decls, `nanoda_bin` 오류 0** (903공개정리).

### 4. 푸리에 극값 상수 $1/\mathcal{C}^+(4)$ 완전 무조건 양면 정리 및 RH 조건부 짧은 구간 소수
- **상태**: **100% 무조건 Lean 4 + `nanoda_bin` 양면 완증($1/\mathcal{C}^+(4)$ 외부 가정 0건) + RH 조건부 소수 구간 연결(명시적 가설) · 출판 우선성 미확정**
- **경로**: [`lean/fourier-extremal-cplus4/`](./lean/fourier-extremal-cplus4/) ([`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md))
- **수학적 명제**:
  - **무조건 양면 부등식** (`SplineGap.Dual.unconditionalTwoSided`): Carneiro–Milinovich–Soundararajan 푸리에 극값 상수 $\mathcal{C}^+(4)$ (`SplineGap.Cplus4`)에 대해
    $$0.85104 \;<\; \frac{1}{\mathcal{C}^+(4)} \;<\; 0.8510511196544499.$$
    상계(`SplineGap.unconditional`, $B_{14}$ 157계수 증인)는 F. Malko의 2026-11-26 상계(`0.851051124384193`)를 **$4.7297431 \times 10^{-9}$** 개선하며, 전역 쌍대 하계(`5319/6250 = 0.85104`, 주기 구간선형 $\times \operatorname{sinc}(x/L)$ 쌍대 구성 + 가우시안 근사항등원)는 모든 허용 함수 전체에서 전역 최적값을 오차 $1.112 \times 10^{-5}$ 이내로 확정합니다.
  - **RH 조건부 소수 구간** (`SplineGap.primeInterval`): 명시적 가설(`RiemannHypothesis`, `MalkoInput`, `FiniteData`) 아래 모든 실수 $x \ge 4$에 대해 $(x, x + 0.8510511196544499\sqrt{x}\log x]$ 안에 소수가 존재합니다(도함수 노름과 $x\ge 2\times 10^{18}$ 여유 $>1.0808$은 Lean 내부에서 무조건 증명).
- **Lean 4 + `nanoda_bin` 인증 범위**:
  - **289개 Lean 4 모듈**(`upper/` 83개, `dual/` 206개) `-DwarningAsError=true -DautoImplicit=false` 컴파일, 금지 구문 0건, 표준 3대 공리 전용.
  - `upper/` (**59,518 decls, `nanoda_bin` 오류 0**, 557공개정리), `dual/` (**88,548 decls, `nanoda_bin` 오류 0**, 241공개정리).

### 5. 세제곱자유 정수 최적 단구간 정리 및 큰 $x$ 상수 개선 (Kumchev 외 정리 2·3)
- **상태**: **100% 무조건 Lean 4 + `nanoda_bin` 완증(미형식화 입력 0건) · 출판 우선성 미확정**
- **경로**: [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) ([`REPORT.md`](./lean/cubefree-short-intervals/REPORT.md))
- **수학적 명제**:
  - **전 범위 $x \ge 2$ 최적 상수** (`Cubefree.cubefree_short_interval_iff`): 모든 실수 $x \ge 2$에 대해 구간 $(x, x + C x^{1/7}\log x]$ 안에 세제곱자유 정수가 존재할 필요충분조건은
    $$C \ge \frac{1}{2^{1/7}\log 2} = 1.3066830388\ldots$$
    입니다(기존 Kumchev 외 정리 2의 $C=5$를 이론상 최적값으로 개선).
  - **큰 $x$ 범위 개선**: $\log x \ge 200 \Rightarrow C=1$ (`Cubefree.Improved.one_from_200`, 기존 $2300$), $\log x \ge 675 \Rightarrow C=1/2$ (`Cubefree.Improved.half_from_675`, 기존 $75{,}000$), $\log x \ge 10^6 \Rightarrow C=33/100$ (`Cubefree.Improved.third_above_million`).
- **Lean 4 + `nanoda_bin` 인증 범위**:
  - **148개 Lean 4 모듈** `-DwarningAsError=true -DautoImplicit=false` 컴파일, 금지 구문 0건, 표준 3대 공리 전용.
  - `OptimalCubefree` (**52,293 decls, `nanoda_bin` 오류 0**), `ImprovedCubefree` / `TailCases` (**47,482 decls, `nanoda_bin` 오류 0**).

### 6. Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1
- **상태**: **손증명 완료 · 부분 Lean 4 + `nanoda_bin` 형식화(해석적 입력 명시) · 출판 우선성 미확정**
- **경로**: [`lean/pritsker-problem-1-4/`](./lean/pritsker-problem-1-4/) ([`REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md))
- **수학적 명제**: $[0,1]$ 위의 모든 정수 다항식형 가중치 $w(x) = \prod_{i=1}^k |Q_i(x)|^{a_i}$ ($0 \ne Q_i \in \mathbb{Z}[x]$, $\deg Q_i \le m_i$, $a_i > 0$, $\alpha = \sum a_i m_i$)와 가중 용량 $c_w = \exp(-V_w)$에 대해
  $$\max_w B(w) = B(w_*), \qquad B(w) := \frac{-2\log c_w}{4\alpha + 3}, \qquad 0.9903591821 < \max_w B(w) < 0.9903591823$$
  이며, 대칭 Jacobi 가중치 $w_*(x) = [x(1-x)]^{u_*/2}$ ($0.391911620 < u_* < 0.391911621$)에서 달성됩니다. 따름정리로 Littlewood 진동 정리 없이 Pritsker 식 (1.14) ($B(w) < 1$)의 직접 퍼텐셜 증명이 따라옵니다.
- **Lean 4 + `nanoda_bin` 인증 범위**:
  - `PritskerProblem14.lean` (**51,156 decls, 타입 오류 0**): $|R(0)R(1)| \ge 1$·끝점 인수분해 대수 환원(`int_poly_potential_bound_all`), 닫힌 식 $V(u)$ 성질, $u=2/5$ 유리수 증인(`rational_witness_two_fifths`), 조건부 상한.
  - `PritskerProblem14Full.lean` (**57,630 decls, 타입 오류 0**): $u_* \in [3/8, 2/5]$ 무조건 존재(`exists_optimal_u_star`), 비공허 실수 조화 최대원리(`h_max_of_harmonic_max_principle`), 조건부 통합 상한(`pritsker_problem_1_4_upgraded`), 명시적 Jacobi 식의 차수·정의상 등호(`pritsker_jacobi_attainment`).
  - `verify_numeric.py`: 표준 라이브러리 `fractions.Fraction`만 사용하는 정확한 유리수 구간 검산기.
  - **손증명 범위(명시적 가설)**: Saff–Totik 변분 부등식 `h_var`, Frostman 등식·Jacobi 평형 퍼텐셜의 연속성·국소 조화성·경계극한, `polyScore`–적분 연결, $V(u_*) = -\log c_{w_*}$ 동일시. 상세 경계표는 [`REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md) 참조.

---

## B. 기존 Lean 형식화 개선 (`lsernau/grh-lean`)

[`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (Apache-2.0) 내부 보조정리의 도구 약화 및 정량 상수 강화입니다. **100% 무조건 Lean 4 + `nanoda_bin` 정리**이며 최상위 RH/GRH 명제는 변경하지 않습니다.

- **경로**: [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) ([`REPORT.md`](./lean/grh-lean-improvements/REPORT.md))

| 모듈 | 대상 정리 | 개선 내용 | `nanoda_bin v0.4.32` 선언 수 |
|---|---|---|---:|
| [`PositiveTypeBypass.lean`](./lean/grh-lean-improvements/PositiveTypeBypass.lean) | `PositiveType.card_mul_sum_det_eq_zero_le` | `AddChar`·유한 Fourier·`EuclideanSpace`·`TensorProduct` 의존성 제거(부분공간 교차 + 양의 정부호 Cauchy–Schwarz, 원본과 동일 명제 수동 대조). | 36,722 (오류 0) |
| [`FewTranslatesBypass.lean`](./lean/grh-lean-improvements/FewTranslatesBypass.lean) | `New.isSpread_of_second_moment` | 문턱값을 $\frac{1+\alpha+3\varepsilon}{2}$에서 $\varepsilon + \min\bigl(\sqrt{\alpha(1+\varepsilon)},\, \alpha + \sqrt{3\alpha\varepsilon}\bigr)$로 강화($\varepsilon=0$에서 날카로운 $\alpha$) + 드롭인 따름정리. | 35,726 (오류 0) |
| [`TwoStageGreedy.lean`](./lean/grh-lean-improvements/TwoStageGreedy.lean) | `FewTranslates.lean` 탐욕 덮개 단계 | 2단계 탐욕 덮개로 선도계수 `5/2 → 3/2` ($\delta=16\varepsilon$) 및 `5/2 → 1` (Poincaré $b^{-4}$ 구간) 강화 + `@` 호환 래퍼. | 36,060 (오류 0) |

---

## C. 기존 유명 정리 형식화 (무조건 Lean 4 + `nanoda_bin`)

아래 항목은 **미형식화 문헌 가설 0건**의 **100% 무조건 Lean 4 + `nanoda_bin` 정리**입니다.

| # | 과제 | 핵심 Lean 선언 | 수학적 내용 | `nanoda_bin v0.4.32` 선언 수 | 경로 |
|---:|---|---|---|---:|---|
| 1 | **Newman 정리 ($\Lambda \ge 0$)** | `Newman.infinitely_many_nonreal_zeros`, `Newman.nonreal_zero_set_infinite`, `Newman.realZeroTimes_nonnegative`, `Newman.newman_conjecture` | 모든 $t<0$에서 $H(t,z)$가 비실근을 무한히 가짐을 증명(ODE 없는 수직 가우스 평균·Bohr 회귀·Hurwitz 전이; 비공허 핵심은 `realZeroTimes_nonnegative`). | 60,225 (오류 0) | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| 2 | **Levinson $1/3$ 정리 (Young 2010)** | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (중복도 포함, 23개 모듈, Young 이동 모멘트). | 70,093 (43선언, 오류 0) | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| 3 | **Matomäki–Radziwiłł (2016, *Annals*) 정리 1** | `MR2016.theorem_1` | 실수값 1-유계 곱셈함수 $f$의 짧은 구간 평균값 정리($C'=20000$ 고정). | 82,089 / 82,093 | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| 4 | **Ingham 영점 밀도 정리** | `control_ingham_density`, `Fourth.shifted_fourth_moment` | $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)}(\log T)^5$ 및 $\zeta$ 4차 모멘트·Littlewood 공식. | 66,949 (오류 0) | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |
| 5 | **짧은 구간 소수 정리 ($\theta > 5/8$)** | `control_ingham_short_primes` | 모든 $\theta>5/8$에서 $\psi(x+x^\theta)-\psi(x)\sim x^\theta$ 및 $p_{n+1}-p_n \ll_\varepsilon p_n^{5/8+\varepsilon}$. | 80,749 (오류 0) | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| 6 | **Conrey–PRZZ Stage 1 (진행 중)** | `Stage1` (`sum_signed_fibers`, `progression_poisson`, `branch_shift_hasSum`) | 부호 이동 섬유 분해, 등차수열 Poisson 합, 절대 수렴 AFE 이동 재합산. | 57,502 (오류 0) | [`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/) |

---

## D. RH 장벽 반례 및 장애물 지도

### D-1. 커널 인증 장벽 반례 (무조건 Lean 4 + `nanoda_bin`)
- **경로**: [`lean/rmap-barriers/`](./lean/rmap-barriers/)
- **선언**: `RMap.f2_zero` (57,279 decls), `B2.continuous_beurling_counterexample` (48,412 decls), `RLang.continuous_beurling_weil_witness` (50,525 decls) — 오류 0.
- 홀수 함수방정식 급수 $f_{\kappa_-}$ ($\kappa_- \approx -3.520$)의 $\operatorname{Re}\rho>2$ 영점, 연속 Beurling $\rho=3/4$ 반례, Weil 이차형식 음수 증인 $Q_{B2.F}(g)=-9/4096<0$ *(참고: `RLang.Q`는 `finsum` 정의라 유한 약수 증인 `B2.F`에만 유효)*.

### D-2. 비형식 RH 장애물 지도 (손증명·수치 검증)
> **범위 주의**: `rh-barrier-map/`의 배제 판정은 **시험한 특정 구성에 대한 손 판정·수치 검증이며 형식 검증된 정리가 아닙니다.**

- **45경로 장벽 지도 & 8개 Deep-Chain** ([`rh-barrier-map/OVERVIEW.md`](./rh-barrier-map/OVERVIEW.md))
- **10라운드 독립 관문 점검 (`G0`–`Gυ`)** ([`rh-barrier-map/independent-gates-G0-Gupsilon/SUMMARY.md`](./rh-barrier-map/independent-gates-G0-Gupsilon/SUMMARY.md))

---

## 검증 기준 및 재현

```bash
# 1. 모든 Lean 소스 SHA-256 무결성 확인
sha256sum -c VERIFIED_CACHE.sha256   # macOS: shasum -a 256 -c VERIFIED_CACHE.sha256

# 2. Mathlib 캐시 받기 및 루트 Lake 타겟(Newman) 빌드
lake exe cache get
lake build

# 3. 정적 스캔 + 전체 프로젝트 격리 빌드 및 #print axioms 검증
sh scripts/verify_all.sh

# 4. Pritsker 문제 1.4 정확한 유리수 구간 검산 실행
python3 -I -O lean/pritsker-problem-1-4/verify_numeric.py
```

> **재현 스크립트 안내**: 저장소 전체의 공식 실행 가능 검증기는 `scripts/verify_all.sh`(`scripts/verify_all.py`)입니다. `lean/` 하위 폴더에 남아 있는 개별 `env.sh`·`replay.sh`·`verify.sh`는 원래 작업 폴더 구조의 **아카이브 기록용이며 직접 실행용이 아닙니다.**

---

## 라이선스
원본 코드·스크립트·문서는 [MIT License](./LICENSE)를 따릅니다. 외부 차용 또는 인터페이스 대상 모듈(`lean/ingham-zero-density/stages1-5/`, `lean/short-interval-primes/`의 Salt 계열 파일 55개, `lsernau/grh-lean` 대상 `lean/grh-lean-improvements/`)은 **Apache-2.0** 라이선스 규정을 준수합니다([`lean/ingham-zero-density/stages1-5/licenses/`](./lean/ingham-zero-density/stages1-5/licenses/), [`lean/grh-lean-improvements/LICENSE`](./lean/grh-lean-improvements/LICENSE)).
