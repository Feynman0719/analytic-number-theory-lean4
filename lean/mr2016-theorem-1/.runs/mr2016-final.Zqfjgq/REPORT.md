# Matomäki–Radziwiłł (2016) Theorem 1

**[신규 파일]** [Theorem 1 증명](MR2016TheoremOne.lean), [정수 예외집합 정의](MR5Definitions.lean), [짧은 구간 증명](MR5ShortTheorem.lean), [긴 구간 증명](MR5LongTheorem.lean), [전체 빌드 순서](modules.txt)  
**[범위]** 모든 $2\le h\le X$, $\delta>0$와 모든 실수값 1-유계 곱셈적 함수에 대해 원문의 정량적 정수 예외집합 상계를 증명했다. 절대상수 $C$는 $f,X,h,\delta$에 균등하고 $C'=20000$이다.  
**[재현 명령]** 프로젝트 루트에서 `sh .runs/mr2016-final.Zqfjgq/verify.sh`를 실행하면 새 실행 디렉터리에서 엄격 컴파일, 명제 대조, 두 독립 커널 검사를 수행한다. [환경](lean-version.txt) · [명제 대조](statement.log) · [본정리의 타입과 공리](TheoremOneAudit.log) · [본정리 단독 nanoda](theorem-kernel.log) · [재현 로그](replay.log)

## 명제와 원문 대조

$S_f(a,b)=\sum_{a\le n\le b} f(n)$로 둔다. 모든 실수 $2\le h\le X$와 $\delta>0$에 대해 다음 부등식을 위반하는 정수 $x\in[X,2X]$를 센다.

$$
\left|\frac{S_f(x,x+h)}{h}-\frac{S_f(X,2X)}{X}\right|
\le \delta + 20000\frac{\log\log h}{\log h}.
$$

그 정수의 개수는 다음 수 이하이다.

$$
CX\left(\frac{(\log h)^{1/3}}{\delta^2 h^{\delta/25}}+
         \frac{1}{\delta^2(\log X)^{1/50}}\right).
$$

| 원문 (pp. 1015–1016) | Lean에서 확인한 내용 |
|---|---|
| 절대상수 $C,C'>1$, $C'=20000$ 가능 | $C>1$을 함수와 세 실수 변수보다 먼저 양화했다. 예외 판정식의 상수는 정확히 20000이다. |
| 실수값 곱셈적 함수, 값이 $[-1,1]$에 속함 | 고정한 시그니처는 $f(1)=1$과 양의 서로소 정수에서의 곱셈성, 모든 양의 정수에서의 절댓값 상계를 사용한다. $f(0)$은 자유롭다. 곱셈성을 서로소 곱 공식만으로 정의해 영함수까지 허용한 형태도 증명했다. |
| 두 합의 양 끝점, 정수 $x$에 대한 예외 | 두 합 모두 닫힌 실수 구간에서 자연수를 센다. $X\ge2$이므로 이 범위의 자연수와 정수는 일치한다. 임계값을 **엄격히 초과**하는 원소를 센다. |
| $h^{\delta/25}$, $(\log X)^{1/50}$와 $\delta^{-2}$ | 예외집합의 정의 두 개와 본정리 시그니처를 1단계 고정본과 각각 문자열 단위로 대조했다. 증명 재생 시 다시 검사한다. |

[Annals 논문 원문](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf) · [고정한 초안](../mr2016-stage1.okFdnk/TargetDraft.lean) · [추가 곱셈성 관례](MR5CoprimeForm.lean) · [대조 스크립트](check_statement.py) · [문장 대조 기록](statement-audit.jsonl)

## 증명의 연결

1. **긴 구간.** $D_N(f,0)=\sum_{p\le N}(1-f(p))/p$로 쓴다. 거리가 크면 3단계에서 증명한 보정된 Halász 평균값 정리와 실수 계수의 거리 부등식으로 누적 평균에서 $(\log N)^{-19/100}$을 절약한다. 작은 거리에서는 $g=\mu*f$에 대해 $\sum_{n\le N}|g(n)|\ll N\exp(D_N(f,0))/\log N$을 증명한다. 바닥함수 오차는 모든 $m\le N$에서 $\sum_{d\le N}|g(d)|$ 이하이다. 두 경우를 결합해 $X\le x\le y\le4X$에서 하나의 중심 $A$에 대해 $|S_f(x,y)-(y-x)A|\ll X(\log X)^{-19/100}$을 얻는다. 이 결과로 $h\ge X/(\log X)^{4/25}$인 범위를 처리한다. [거리 부등식](MR5Repulsion.lean) · [뫼비우스 계수 상계](MR5MobiusMean.lean) · [공통 중심](MR5SlowVariation.lean) · [실수 끝점](MR5LongWindow.lean)
2. **짧은 구간의 평균제곱.** $L=\log X$, $R=L^{-4/25}$로 둔다. 체로 제한한 계수에 대한 두 상대 길이 창의 정확한 로그 좌표 Parseval 등식을 증명했다. 승수 차로 저주파를 제어하고, 중주파와 고주파는 4단계 §8 Proposition 1로 제어한 뒤 고주파의 이진 구간을 모두 합했다. 가법 구간은 한 상대 길이 창을 평균해 복원한다. 내부 정수는 가중치 1로 들어가고 양 끝점 오차는 명시적으로 남는다. 정수 시작점들의 겹침 수를 세어 적분 평균제곱을 표본의 합으로 이식했다. [Parseval 등식](MR5LogWindow.lean) · [Proposition 1 적용](MR5RelativeMain.lean) · [끝점 오차](MR5LogSmoothing.lean) · [정수 표본](MR5Sampling.lean) · [예외 개수](MR5ExceptionalTransfer.lean)
3. **체와 지수.** 체에서 빠진 정수를 $1.01X\sum_{j\le J}\log P_j/\log Q_j$로 제어했다. $u=\min((19/20)\log h,\sqrt L)$, $\ell=\max((7/25)\delta u,6000\log u+1)$에서 시작한다. 다음 블록의 $\log Q$는 이전 $\log Q$의 제곱으로 택하고, $\log P/\log Q$는 매번 4로 나눈다. 이 선택은 §2의 두 간격 조건을 만족하며, 밀도 손실의 합은 $(4/3)\ell/u$ 이하이다. 가법 구간에 사용하는 상대 로그 길이는 $s=e^u/X$이다. 체 손실, 끝점 오차, 평균제곱을 대입하고 $\delta$가 아주 작거나 큰 경우 및 유계 $h,X$를 합쳐 원문의 두 항을 얻는다. [미포함 정수의 개수](MR5Omitted.lean) · [블록 구성](MR5BlockChoice.lean) · [지수 및 상수 대조](MR5ParameterBounds.lean) · [문턱값 계산](MR5LossBudget.lean) · [최종 결합](MR2016TheoremOne.lean)

## 검증

- 컴파일 환경은 Lean 4.36.0과 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`이다. 모든 신규 증명 파일에 `-DwarningAsError=true`를 적용한다. [버전과 커밋](lean-version.txt) · [소스 해시](SOURCE.sha256) · [앞 단계 입력 해시](DEPENDENCIES.sha256)
- 본정리 단독 루트에서 nanoda가 **82,089개 의존 선언**을 오류 없이 검사했다. 중간 정리를 함께 지정한 36개 검증 루트에서는 82,093개 선언을 검사했다. 두 수는 각각의 의존 선언 합집합의 크기이다. 허용한 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 완전한 타입과 실제 공리 출력은 원본 Lean 로그에서 확인할 수 있다. [본정리 타입과 공리](TheoremOneAudit.log) · [본정리 단독 커널](theorem-kernel.log) · [전체 검사 루트](roots.txt) · [전체 커널](kernel.log)
- 정리와 두 정의의 원본 대조를 빌드와 별도로 수행했다. 1단계 초안의 증명 자리는 이번 증명의 의존 경로에 들어가지 않는다. 새 디렉터리 재현은 앞 단계의 해시를 검사한 캐시와 고정 Mathlib을 사용해 이번 실행의 모든 모듈을 다시 빌드한다. [대조 결과](statement.log) · [재현 절차](verify.sh) · [재현 로그](replay.log)
- 새 폴더에서 51개 Lean 모듈을 재빌드한 뒤 두 커널 검사를 다시 실행했다. 재현 스크립트의 종료 코드는 0이었다. 본정리 단독 내보내기(744,022,927바이트)와 전체 36개 루트 내보내기(744,600,990바이트)는 각각 두 실행에서 바이트 단위로 일치했다. [재현한 본정리 단독 커널 로그](../mr2016-proof-replay.KVb41f/theorem-kernel.log)

## 기준 8

| 확인 항목 | 결과 |
|---|---|
| 알려진 비자명 정리를 자급 증명으로 재증명했는가 | 예. Matomäki–Radziwiłł (2016) Theorem 1을 앞 단계에서 증명한 해석적 입력과 함께 재증명했다. |
| 알려진 최선 지수·상수·범위를 개선했는가 | 아니오. 원문에 명시된 지수와 문턱값을 달성했다. |
| 남은 미해결 명제가 RH·qRH급보다 약해졌는가 | 아니오. 이번 실행의 대상은 MR2016 Theorem 1이다. |
