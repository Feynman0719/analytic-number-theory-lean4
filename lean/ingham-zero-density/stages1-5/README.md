# Ingham 영점 밀도 대조 과제 · 증명 및 Lean 소스 (Stages 1–5 기록)

> **참고**: 이 문서는 1–5단계 아카이브 당시의 기록입니다. 최종 6단계(`control_ingham_density`)는 [`../stage6/control-stage6.9mTAxi/Closure.lean`](../stage6/control-stage6.9mTAxi/Closure.lean)에서 완결되었으며, 현재 저장소 전체(`static_scan.sh`)에서 `sorry`는 0건입니다.

2026년 11월 29일 기준 ①부터 ⑤까지 증명했다. 마지막 정리 `Stage6Check.rectangle_count`는 제타 영점의 중복도 포함 계수를 보간한 모멘트와 직사각형의 경계 오차로 제한한다. 전 범위의 Ingham 밀도 정리를 얻는 ⑥은 미완성이다. [현재 도달한 정리](runs/control-gabriel.sgPYw1/Stage6Check.lean) · [전체 목표 초안](runs/control-ingham.rLK6G6/TargetDraft.lean)

## 무엇을 증명했나

목표에서 한 절대상수 $C>0$가 모든 $1/2\le\sigma\le1, T\ge2$에 대해
$$
N(\sigma,T)\le C T^{3(1-\sigma)/(2-\sigma)}(\log T)^5
$$
를 만족해야 한다. $N$은 $\Re\rho\ge\sigma, 0<\Im\rho\le T$인 제타 영점을 해석적 중복도로 센다. $M_K(s)=\sum_{1\le n\le K}\mu(n)n^{-s}$, $f_K=\zeta M_K-1$, $h_K=1-f_K^2$이다. 아래 표의 번호는 보조 과제 번호이며 1단계 문헌 조사 뒤 실행한 2–6단계와 대응한다. [선정 조사](runs/control-survey.Ijp45m/SURVEY.md)

| 과제 | 결과와 적용 조건 | 증명 코드 | 원 검증 시 nanoda 선언 수¹ |
|---|---|---|---:|
| ① 영점 계수 | $N(\sigma,T)$가 유한하며, 그 상계는 임의의 유한 부분집합에 대한 중복도 합의 상계와 동치다. | [ZeroCount.lean](runs/control-ingham.rLK6G6/ZeroCount.lean) | 60,644 |
| ② Littlewood 공식 | 경계에 영점이 없는 직사각형에서 가중 영점 합을 두 수직변의 로그 적분 및 두 수평변의 편각 적분으로 표시했다. 실제 검출함수에 적용해 작은 양의 이동 $e$와 경계 오차를 처리했다. | [일반 공식](runs/control-littlewood.TQHlvl/Formula.lean) · [왼쪽 적분으로의 환원](runs/control-littlewood.TQHlvl/RightEdge.lean) | 64,759 |
| ③ 뫼비우스 평균제곱 | $K\ge2$, $T\ge0$, 임의의 실수 $e$에서, 구간 $[e,T+e]$ 위 $M_K(1/2+it)$의 제곱 적분은 $\ll(T+K)\log K$이다. $\beta=1+\delta/\log K$, $\delta>0$이면 $f_K(\beta+it)$의 제곱 적분은 $\ll_\delta(1+T/K)\log^2K$이다. | [SharpMean.lean](runs/control-meansquare.l9S8BC/SharpMean.lean) | 62,549 |
| ④ 임계선 모멘트 | $T\ge2, 0\le e\le1$에서 임계선의 제타 4차 모멘트가 $\ll T\log^4 T$임을 증명했다. ③과 Hölder 부등식으로 같은 구간에서 $f_K$의 $4/3$차 모멘트를 얻었다. | [제타 4차](runs/control-fourth.3Gkple/FourthMoment.lean) · [혼합 모멘트](runs/control-fourth.3Gkple/Mixed.lean) | 61,650 |
| ⑤ Gabriel 보간 | $1/2\le x\le\beta\le3/2, T\ge2, 0<e\le1$에서 ③과 ④를 연결했다. $\theta=(x-1/2)/(\beta-1/2)$이면 차수는 $p=4/(3-\theta)$다. $f_K$의 모멘트에는 극 보정이 들어가고, ②에 필요한 $\log\lvert h_K\rvert$ 적분의 작은 높이 비용은 2 이하이다. | [보간 증명](runs/control-gabriel.sgPYw1/Convexity.lean) · [최종 합성](runs/control-gabriel.sgPYw1/Stage6Check.lean) | 66,901 |

¹ 각 실행의 전이 의존성을 포함한 검사 수다. 공통 의존성을 여러 회차가 함께 사용한다. 각 단계의 새 선언 집계, 가설, 소요 시간은 해당 폴더의 `REPORT.md`에 있다. 다섯 단계의 완성 결과에서 미형식화 문헌 입력은 0개다.

**남은 ⑥.** $1/2<a\le\sigma\le1$이면 충분히 작은 양의 $e$에 대해 ⑤를 ②의 왼쪽 선 $x=a-e$에 적용할 수 있다. $a=1/2$이면 이 선이 보간 띠 밖에 있다. $K,a$ 선택, 변위 극한, 임계선 근방 끝점 처리와 균등 추정이 남았다. [⑤의 정확한 부등식과 조건](runs/control-gabriel.sgPYw1/REPORT.md)

## 소스와 검증 기록 읽기

각 실행 폴더에는 원본 Lean 소스, 사용한 외부 모듈의 적응본, 보고서, 공리 출력, nanoda 설정과 영수증을 넣었다. ①의 공리는 `compile.log`, ②–⑤의 공리는 `axioms.log`와 해당 `compile.log`에서 확인한다. `TargetDraft.lean`의 최종 목표와 `semantic/Types.lean`의 명제 단독 검사에 남은 `sorry`는 재빌드 대상에서 제외된다. 증명된 대조용 정리와 인증서는 재빌드에 포함된다.

이 ZIP은 소스를 중심으로 구성했다. Mathlib 실행 환경, 빌드 캐시, 대용량 커널 내보내기와 문헌 PDF는 별도다. 원본 회차 보고서와 스크립트의 일부 경로는 당시 워크스페이스를 기준으로 한다. ZIP 전체의 무결성 검사는 최상위 `SHA256SUMS`를 쓴다. 회차별 동명 파일은 당시 실행의 기록이다.

## 재현

압축을 푼 뒤 이 README가 있는 폴더에서 실행한다. Python 3, Git, elan과 Lean 4.36.0이 필요하다. Lake 환경 파일에 Mathlib 커밋 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`와 의존성 버전을 고정했다.

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 rebuild.py
```

이미 컴파일된 같은 Lake 환경이 있으면 `python3 rebuild.py --packages /path/to/.lake/packages`를 쓴다. 스크립트는 고정 커밋을 확인하고 새 `build-*` 디렉터리에서 다섯 단계를 의존 순서대로 `-DwarningAsError=true`로 컴파일한다. 호환되는 `leanexport`와 `nanoda_bin`이 PATH에 있으면 `--kernel`을 추가해 다섯 단계의 증명을 다시 내보내고 독립 커널로 검사할 수 있다. 실행별 컴파일·커널 기록은 새 빌드 폴더에 남는다.

배포 점검에서 수록한 소스를 풀어 다섯 단계의 컴파일과 nanoda 검사를 새로 실행했다. [재검증 결과](verification/SUMMARY.txt)
