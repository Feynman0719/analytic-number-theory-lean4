# MR2016 3단계 · 보정된 Halász 평균값 정리와 §3 Lemma 3

**[신규 파일]** [최종 정리](MR3SectionThree.lean), [거리 하계](MR3Distance.lean), [34개 Lean 파일의 빌드 순서](modules.txt), [검증 정리 50개](roots.txt), [타입·공리 출력](MR3Audit.log), [커널 영수증](kernel.log)  
**[범위]** 실수값 곱셈적 함수에 대해 모든 \(X\ge2\)에서 \(\sigma=1\) 보정 일반형을 증명했다. §3 Lemma 3의 가중합에는 \((\log X)^{-1/16}\)을 직접 얻었고, 원문의 두 항 상계도 증명했다. MR Theorem 1의 예외집합 상계는 후속 과제다.  
**[재현 명령]** 프로젝트 루트에서 `sh .runs/mr2016-stage3.XtfJoy/verify.sh`. 새 폴더에서 34개 파일을 다시 컴파일하고 50개 정리의 의존 선언 전체를 nanoda로 검사한다. [버전](lean-version.txt) · [입력 해시](SOURCE.sha256) · [재현 로그](replay.log)

## 최종 명제와 원문 대조

\(L=\log X\)라 쓰고 \(M=\min_{|v|\le T_0}\sum_{p\le X}(1-f(p)\cos((t+v)\log p))/p\)로 둔다. 실수 구간의 양 끝을 포함해 정수 \(n\)을 합산한다. [MR §3, pp. 1025–1026](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=11)

| 항목 | 검사한 Lean 명제 및 적용 범위 |
|---|---|
| 함수 | \(f(1)=1\), 양의 서로소 \(m,n\)에서 \(f(mn)=f(m)f(n)\), 모든 양의 \(n\)에서 \(\lvert f(n)\rvert\le1\). 두 최종 정리 모두 \(f(0)\)은 자유다. |
| 보정된 Lemma 1 | 절대상수 \(C>0\) 하나에 대해 모든 실수 \(X\ge2,\ t\in\mathbb R,\ T_0\ge1\)에서 \(\left|\sum_{X\le n\le 2X} f(n)n^{-1-it}\right|\le C((1+M)e^{-M}+1/T_0+\log L/L)\). 최소값의 달성과 \(2\le X<e\)에서 \(\log L<0\)인 경우까지 처리했다. [전체 범위 정리](MR3SectionThree.lean) |
| Lemma 3의 가중치 | 분모는 \(1+\#\{p\mid n:P\le p\le Q,\ p\text{ 소수}\}\)다. 서로 다른 소수를 세므로 소수 거듭제곱이 가중치의 지수를 늘리지 않는다. [정의 및 적분 항등식](MR3Weighted.lean) |
| Lemma 3의 양화사 | 임의의 고정 실수 \(A\)에 대해 \(C_A>0\) 하나가 모든 \(X\ge Q\ge P\ge2\), \(L^{1/16}\le t\le X^A\), 모든 허용 \(f\)에 적용된다. [타입과 공리](MR3Audit.log) |

원문 Lemma 1의 주항은 \(Me^{-M}\)이다. \(f(n)=1,\ t=0,\ T_0=X=N\in\mathbb N\)이면 \(M=0\)이고 왼쪽은 적어도 \(1/2\)다. 반면 \(1/N+\log\log N/\log N\to0\)이다. `not_printed_lemma_one`은 이 특수화에 공통 상수가 존재할 수 없음을 증명한다. 사용자가 선택한 \((1+M)e^{-M}\)은 Granville–Soundararajan의 일반 곱셈적 함수용 Corollary 1에서 얻는 차수다. 그 문헌에서 \(\min\)의 반경이 \(2T\)이므로 내부 매개변수를 \(T_0/2\)로 옮기고 \(1\le T_0<2\)를 따로 다뤘다. [반례 인증](MR3Printed.lean) · [Granville–Soundararajan, Corollary 1](https://doi.org/10.4153/CJM-2003-047-0)

## 거리가 주는 절약

\(\ell=L^{49/64}\)라 두면 2단계의 영주파수 잔여항과 부분합으로
\[
\sum_{e^\ell<p\le e^L}p^{-1}=\frac{15}{64}\log L+O(\ell^{-1})
\]
을 얻는다. `section_three_distance`에 대입한 결과, 고정 \(A\ge0\)마다 충분히 큰 \(X\)에서 모든 \(1\le|\alpha|\le X^A\)와 소수에서 \(|f(p)|\le1\)인 실수 계수에 대해
\[
D(f,n^{i\alpha};X)^2\ge\frac{285}{4096}\log L-\frac{K}{L^{49/64}}.
\]
\(K\)는 절대상수이고 \(X\)의 하한은 \(A\)에 의존할 수 있다. \(285/4096>1/16\)이기 때문에 \((1+M)\)까지 흡수된다. \(T_0=L^{1/16}/2\)로 택해 \(t+v\)가 거리 하계 범위에 있게 했다. 이 결과의 거리 계수는 원문 Lemma 2에 나오는 더 큰 계수와 다르다. 여기서 얻은 계수로 Lemma 3의 지수가 닫힌다. [Mertens 블록](MR3Mertens.lean) · [거리 하계](MR3Distance.lean) · [지수 산술과 주파수 범위](MR3Saving.lean)

## 평균제곱에서 개별 합까지

| 단계 | 입출력과 사용한 자산 |
|---|---|
| 1. 오일러 곱 | \(p\le X\)인 소수의 모든 거듭제곱을 포함하는 유한 개의 국소 인자를 실제 매끄러운 수 지지 Dirichlet 급수와 동일시했다. 각 소인자를 지운 곱도 곱셈적 계수로 나타내어 \(p=2\)를 포함하는 로그 가중 급수의 오차를 제어했다. [급수 식별](MR3SmoothSeries.lean) · [국소 오차](MR3EulerRemainder.lean) · [도함수 추정](MR3Interior.lean) |
| 2. Mellin 평균제곱 | 코시 핵의 푸리에 변환과 지수 감쇠 절단의 내적을 계산해 급수에 대한 Mellin–Plancherel을 증명했다. 큰 주파수 꼬리에는 Ingham 캐시의 `weighted_mean`을 적용했다. [Mellin 항등식](MR3MellinMean.lean) · [큰 주파수](MR3FrequencyTail.lean) · [전체 적분](MR3MeanEnergy.lean) |
| 3. 로그 평균 | \(S(e^u)=\sum_{1\le n<e^u}f(n)n^{-it}\)라 두면 \(0\le u\le L\)에서 원래 계수의 부분합을 복원한다. \(v/2<u\le v\)마다 감쇠 \(a=1/v\)를 쓰고 \(v\asymp\max(1,Le^{-M})\)까지 합산해 \(\int_0^L e^{-u}\lvert S(e^u)\rvert du\ll L(1+M)e^{-M}+L/T+1+\log L\)를 얻었다. 여기서 내부 거리 반경은 \(2T\)다. [날카로운 절단](MR3PrefixEnergy.lean) · [구간별 상계](MR3PrefixBand.lean) · [합산](MR3LogMean.lean) |
| 4. 개별 부분합 | \(\log n=\sum_{d\mid n}\Lambda(d)\)를 전개하고 소수 거듭제곱과 \(p\mid m\)인 항을 별도로 합산했다. \(S(N/d)\)를 \(d-d^{3/4}/4\le y<d\)에서 평균할 때 Track A의 \(\theta=3/4\) 소구간 \(\psi\) 정리가 가중 중복도를 제한한다. \(y=Ne^{-u}\)로 치환해 3단계 로그 평균에 연결하고 Abel 부분합으로 원래 닫힌 구간을 복원했다. [소구간 중복도](MR3PrimeWindow.lean) · [산술 평균](MR3Averaging.lean) · [서로소 오차](MR3Convolution.lean) · [Halász 일반형](MR3Halasz.lean) |

## Lemma 3

\(k(n)=\#\{p\mid n:P\le p\le Q\}\)이면 \(1/(1+k(n))=\int_0^1 z^{k(n)}\,dz\)이다. 서로소인 두 수의 소인자 집합은 겹치지 않으므로 모든 \(0\le z\le1\)에서 \(g_z(n)=f(n)z^{k(n)}\)가 다시 실수값 1-유계 곱셈적 함수다. 이에 보정된 Lemma 1과 거리 하계를 적용하면
\[
 |R(1+it)|\le C_A L^{-1/16}
\]
을 얻는다. 이 식의 상수는 \(P,Q,f,t,X\)에 대해 균등하다. \(2\le P\le Q\le X\)에서 \(\log Q/\log P\ge1\)이고 지수함수 항은 양수이므로, 다음 원문 형태도 별도 Lean 정리로 성립한다. [강한 상계와 원문형](MR3SectionThree.lean) · [원문 Lemma 3](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=12)

\[
 |R(1+it)|\le C_A\left[
 \frac{\log Q}{L^{1/16}\log P}
 +L\exp\left(-\frac{L}{3\log Q}\log\frac{L}{\log Q}\right)\right].
\]

## 검증 기록

Lean 4.36.0과 Mathlib 커밋 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`를 사용했다. 이 실행의 34개 Lean 소스에 `sorry`, `admit`, 신규 `axiom`이 없다. 50개 정리를 각각 `#check` 및 `#print axioms`로 확인했다. 독립 커널은 이 루트의 합집합에서 전이 의존 선언 **81,425개**를 검사했다. 허용 공리는 `propext`, `Classical.choice`, `Quot.sound` 세 개이며 다른 공리가 발견되면 실패하도록 설정했다. [컴파일 및 공리 출력](MR3Audit.log) · [nanoda 설정](kernel.json) · [검사 결과](kernel.log)

독립 재빌드에서는 기존 3단계 `.olean`을 복사하지 않는다. 2단계와 control 캐시의 해시, 고정 Mathlib 커밋을 확인하고 모든 소스를 `-DwarningAsError=true`로 컴파일한 뒤 다시 export한다. 이번 재빌드도 종료 코드 0으로 81,425개 선언을 통과했고, 두 실행의 타입·공리 출력과 내보낸 증명 파일은 바이트 단위로 일치했다. [재빌드 커널 영수증](../mr2016-stage3-replay.NwhFhm/kernel.log) · [입력·캐시 지문](DEPENDENCIES.sha256) · [재현 스크립트](verify.sh) · [재현 로그](replay.log) · [명제 대조 기록](statement-audit.jsonl)

기준 8의 ①은 **예**다. 실수값 곱셈적 함수의 보정된 Halász 평균값 정리와 MR Lemma 3을 입력 가설 없이 재증명했다. ②는 **아니오**다. 원문 Lemma 3의 우변에서 \(P,Q\)에 따른 손실을 없앴지만 문헌 전체의 최선 지수·상수 개선을 주장할 근거는 조사하지 않았다. ③은 **아니오**다. 이번 과제는 MR §3이며 RH·qRH 환원을 수행하지 않았다.

MR Theorem 1의 정확한 예외집합 상계는 1단계 초안에 남아 있다. 이 실행의 최종 정리는 §3의 입력을 제공한다. Theorem 1까지는 나머지 절의 Dirichlet 다항식 평균제곱 및 큰값 추정과 짧은 구간 예외집합 환원을 결합해야 한다. [1단계 목표](../mr2016-stage1.okFdnk/TargetDraft.lean) · [의존 계획](../mr2016-stage1.okFdnk/PLAN.md)
