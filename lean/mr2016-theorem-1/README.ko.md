# 짧은 구간에서 곱셈적 함수의 평균은 얼마나 달라지는가?

Matomäki–Radziwiłł (2016), *Multiplicative functions in short intervals*, Theorem 1의 전체 정량적 진술을 Lean으로 증명했다. 논문 원문은 https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf 의 1015–1016쪽이다.

## 증명한 내용

실수값 곱셈적 함수 $f$가 양의 정수에서 $|f(n)|\le1$을 만족한다고 하자. $2\le h\le X$이고 $x$가 $[X,2X]$의 정수일 때, 길이 $h$인 구간의 평균과 기준 구간의 평균 차이를
$$
D(x)=\left|\frac1h\sum_{x\le n\le x+h} f(n)-\frac1X\sum_{X\le n\le2X} f(n)\right|
$$
로 둔다. 두 합 모두 끝점을 포함한다. 임의의 $\delta>0$에 대해
$$D(x)>\delta+20000\frac{\log\log h}{\log h}$$
인 시작점 $x$의 개수는 다음 값 이하이다.
$$
CX\left(\frac{(\log h)^{1/3}}{\delta^2 h^{\delta/25}}+
          \frac1{\delta^2(\log X)^{1/50}}\right).
$$
하나의 절대상수 $C>1$이 모든 $f,X,h,\delta$에 동시에 적용된다. 예를 들어 $f=\mu$이면, 짧은 구간의 뫼비우스 함수 평균이 긴 구간 평균에서 지정한 오차보다 크게 벗어나는 시작점이 몇 개인지 이 식으로 제한한다. $\delta$를 고정하고 $h,X$를 크게 하면 예외의 비율에 대한 상계가 0으로 간다.

## 코드는 어디서 읽는가?

1. [정의](.runs/mr2016-final.Zqfjgq/MR5Definitions.lean)에서 두 구간의 합과 예외집합을 확인할 수 있다.
2. [최종 정리](.runs/mr2016-final.Zqfjgq/MR2016TheoremOne.lean)의 `MR2016.theorem_1`이 모든 범위를 합친다. [긴 구간](.runs/mr2016-final.Zqfjgq/MR5LongTheorem.lean)에서는 누적합에 공통인 평균을 찾아 양 끝점에서 빼고, [짧은 구간](.runs/mr2016-final.Zqfjgq/MR5ShortTheorem.lean)에서는 소인수 조건을 만족하는 정수에 대한 평균제곱과 이 조건에서 빠진 정수의 개수를 결합한다.
3. [증명 해설 및 원문 대조](.runs/mr2016-final.Zqfjgq/REPORT.md)에 핵심 부등식과 각 Lean 파일이 연결되어 있다. [타입과 공리](.runs/mr2016-final.Zqfjgq/TheoremOneAudit.log) 및 [독립 커널 로그](.runs/mr2016-final.Zqfjgq/theorem-kernel.log)가 본정리 단독 검사 결과다. nanoda가 의존 선언 82,089개를 검사했다. 표준 공리는 propext, Classical.choice, Quot.sound이며 미증명 가설은 없다.
4. 1단계의 TargetDraft.lean은 명제 대조용 초안이다. 완성된 증명의 진입점은 위의 MR2016TheoremOne.lean이다. Mac의 Finder에서 숨김 폴더 .runs를 보려면 Command–Shift–마침표를 누른다.

## 재검증

압축을 푼 폴더에서 아래 명령을 실행한다. 원래 검증 환경은 macOS arm64, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842이다. 동일한 Lean 및 빌드된 Mathlib 환경, leanexport, nanoda_bin, python3, git, shasum, rg가 필요하다. MATHLIB_PACKAGES에는 해당 Mathlib 체크아웃을 포함하는 Lake packages 디렉터리를 지정한다. lean, leanexport, nanoda_bin은 PATH에서 실행할 수 있어야 한다.

```sh
sh .runs/mr2016-final.Zqfjgq/verify.sh
```

스크립트는 포함된 앞 단계 캐시를 해시 대조하고 새 폴더에 최종 모듈을 재빌드한 뒤 증명을 내보내 독립 커널을 실행한다. 대용량 NDJSON 내보내기는 이 과정에서 재생성된다. Ingham과 Track A의 기반 소스는 별도의 Ingham-Track-A.zip에 담겨 있다.
