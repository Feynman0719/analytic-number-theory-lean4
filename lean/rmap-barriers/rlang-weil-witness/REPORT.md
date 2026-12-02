# 4단계 R-Lang · 연속 Beurling 계의 Weil 양성 실패

결합 정리 `RLang.continuous_beurling_weil_witness`는 양의 연속 소수 밀도 하나가 생성한 계에서 오일러곱·정수 계수함수·유리형 약수·음수 시험값을 함께 준다. 기존 `B2.continuous_beurling_counterexample`를 직접 import했다. 같은 정수 측도 $ν$가 $x≥1$에서 $ν([1,x])=x/4+3/4$를 만족하고, $\Re s>1$에서 그 Mellin 변환이 오일러곱 및 $F(s)=(s-3/4)/(s-1)$과 일치한다. [결합 정리](B2WeilWitness.lean#L50) · [기존 B2a](../rmap-b2a.vJedXG/B2a.lean#L90) · [재사용한 산출물의 해시](B2_IMPORT.sha256)

## 시험함수와 부호

원점 중심, 안쪽 반지름 1, 바깥 반지름 2인 매끄러운 범프 $b$를 썼다. 이 범프 자체가 짝함수이므로 설계의 $(b(u)+b(-u))/2$와 일치한다. $h=b/\int_{\mathbb R} b(u)e^{u/4}\,du$로 놓고 분모의 양성과 $\int h(u)e^{\pm u/4}\,du=1$을 증명했다. $g=h'/4-h'''$도 매끄럽고 콤팩트 지지다. 실수 $w$에서 세 번 부분적분하면
$$
\int_{\mathbb R} g(u)e^{wu}\,du
= (w^3-w/4)\int_{\mathbb R} h(u)e^{wu}\,du.
$$
중심 변환 $G_g(s)=\int g(u)e^{(s-1/2)u}\,du$에서 $w=s-1/2$를 대입한 네 값은 다음과 같다. [범프·부분적분·평가값](WeilTest.lean)

| $s$ | $0$ | $1$ | $3/4$ | $1/4$ |
|---|---:|---:|---:|---:|
| $G_g(s)$ | $0$ | $0$ | $-3/64$ | $3/64$ |

모든 복소 $s$에서 자기합성곱 $C_g(t)=\int g(u)g(u-t)\,du$의 변환은 $G_g(s)\overline{G_g(1-\bar s)}$다. 이 곱의 실수부에 각 점의 `meromorphicOrderAt`를 곱해 합한다. $F$의 차수는 $3/4$에서 $+1$, $1$에서 $-1$, 나머지 모든 복소점에서 0이다. 극 $1$의 기여는 소거 조건으로 0이며, $1/4$는 영점 $3/4$에 대응하는 시험함수의 평가점이다. 따라서 전체 유한 약수에 대해
$$
Q_F(g)=(-3/64)(3/64)=-9/4096<0.
$$
따름정리는 `¬ RLang.WeilPositive B2.F`다. 이 판정의 범위는 B2a 유리함수의 유한 약수에 대한 스펙트럼 측이다. [자기합성곱 정리](WeilTest.lean#L21) · [이차형식 정의](Criteria.lean#L27) · [차수와 이차값](B2WeilWitness.lean#L19)

## 외부 선행 결과와 분류

- Bulka `35df682f`는 고전 리만 ξ의 Li 계수 양성과 RH의 동치를 다룬다. [Li 정리](https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/comparator/Solution.lean#L35)
- LeanLab `92744f53`은 Lean 4.31.0에서 콤팩트 지지 복소 시험함수의 산술측 Weil 양성 동치와 양의 자연수 척도 Báez-Duarte 폐포 동치를 제공한다. [도구 버전](https://github.com/Ryugu-07/lean-lab-rh/blob/92744f532cafe0124db47425dbadf4a7e70d2b32/lean-toolchain) · [Weil](https://github.com/Ryugu-07/lean-lab-rh/blob/92744f532cafe0124db47425dbadf4a7e70d2b32/LeanLab/Riemann/WeilCompactPositivityCriterion.lean#L842) · [Báez-Duarte](https://github.com/Ryugu-07/lean-lab-rh/blob/92744f532cafe0124db47425dbadf4a7e70d2b32/LeanLab/Riemann/BaezDuarteForwardLimit.lean#L1645)

두 저장소의 동치 정리는 문헌으로만 기록했다. 이번 로컬 인증은 세 모듈의 B2a 반례 테스트베드까지다. 고전 동치의 4.36.0 이식은 보류이며 **R-Lang 인프라, RH 진전 척도 미집계**로 분류한다. [승인 설계](../rlang-plan.16cT0D/PLAN.md)

## 재현

현재 프로젝트 루트에서 다음 명령을 실행한다.

```sh
cd .runs/rlang-b2-weil.omm27o
shasum -a 256 -c SOURCE.sha256
shasum -a 256 -c RECEIPT.sha256
sh reproduce.sh
```

재현 스크립트는 고정 Mathlib 커밋과 기존 B2a의 소스·영수증·import할 8개 `.olean`의 해시를 확인한다. 새 하위 디렉터리에서 세 모듈을 경고 오류 모드로 빌드하고, 6개 정리의 공리 출력을 대조한다. 이어 증명 의존 폐포를 내보내 허용 목록 밖의 공리를 오류로 처리하는 `nanoda_bin` 검사를 실행하고 원 영수증과 대조한다. [재현 스크립트](reproduce.sh) · [커널 설정](kernel.json) · [소스 해시](SOURCE.sha256)

두 새 빌드 디렉터리에서 Lean 4.36.0 / Mathlib `fc4f59e5`의 `-DwarningAsError=true` 빌드와 엄격 커널 검사가 모두 종료 코드 0으로 끝났다. 두 번 모두 50,525개 선언을 통과했고, 6개 정리의 공리는 각각 `propext`, `Classical.choice`, `Quot.sound`였다. 세 새 소스의 금지 구문 검사도 통과했다. 두 `proofs.ndjson`의 SHA-256은 모두 `b4e31934c68e8ea15edd1b6e14f560710e4c66dbc5396dbc3bb185aca97eb2ef`이고 영수증 전체가 일치했다. [환경](version.log) · [공리 출력](B2WeilWitness.log) · [커널 로그](nanoda.log) · [원 영수증](RECEIPT.sha256) · [재현 기록](reproduction.log)
