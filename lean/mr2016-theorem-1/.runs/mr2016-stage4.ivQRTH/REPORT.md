# MR2016 4단계 · §6 Lemma 13과 §8 Proposition 1

**[신규 파일]** [§6 Lemma 13](MR4MixedMean.lean), [§8 Proposition 1](MR4Bounded.lean), [§2 구간 조건](MR4Parameters.lean), [전체 파일과 빌드 순서](modules.txt), [타입·공리 출력](MR4Audit.log)  
**[범위]** §6 혼합 평균제곱과 §8 주 다항식의 전 주파수 평균제곱을 증명했다. §8.3에 3단계 Lemma 3의 가중합 절약을 적용했다. Theorem 1의 짧은 구간 예외집합 상계는 후속 단계에 남는다.  
**[재현 명령]** 프로젝트 루트에서 `sh .runs/mr2016-stage4.ivQRTH/verify.sh`를 실행한다. [고정 버전](lean-version.txt) · [소스 해시](SOURCE.sha256) · [이전 단계 입력 해시](DEPENDENCIES.sha256) · [재현 로그](replay.log)

## 원문과 최종 타입

\(L=\log X\), \(T_0=L^{1/15}\)로 둔다. \(\mathcal S_X\)는 \(X\le n\le 2X\)에서 모든 \(1\le j\le J\)에 대해 \([P_j,Q_j]\) 안에 \(n\)의 소인수가 있는 정수의 집합이다. \(F(1+it)=\sum_{n\in\mathcal S_X} f(n)n^{-1-it}\)에 대해 최종 정리가 주는 상계는

\[
\int_{T_0}^T |F(1+it)|^2\,dt
 \le C_\eta\left(1+\frac{TQ_1}{X}\right)
 \left(\frac{(\log Q_1)^{1/3}}{P_1^{1/6-\eta}}+L^{-1/50}\right).
\]

\(0<\eta<1/6\)을 고정하면 \(C_\eta>0\)와 \(X\)의 하한을 먼저 택한다. 그 뒤 구간열, \(J\), 실수값 곱셈적 함수 \(f\), 모든 높이 \(T\ge0\)에 동시에 적용된다. 최종 타입의 함수 가정은 양의 정수에서 \(|f(n)|\le1\)과 서로소 양의 정수에서의 곱셈성이다. \(f(0)\)은 자유이며 영함수도 포함한다. [Annals §2 p. 1020](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=6) · [§8 p. 1037](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=23)

| 원문의 항목 | Lean 대응 및 경계 |
|---|---|
| §6의 \(Q^\ell A\) | 소수 \(Y_1\le p\le2Y_1\)와 정수 \(X/Y_2\le m\le2X/Y_2\)의 양 끝을 포함한다. 복소 계수의 노름은 지지집합에서 각각 1 이하이다. 적분은 \([-T,T]\)이다. |
| §6의 \(\ell\)과 상수 | \(X>0,\ Y_1>1,\ Y_2\ge1,\ T\ge0\)에서 \(\ell=\lceil\log Y_2/\log Y_1\rceil\). 하나의 절대상수로 \((T/X+2^\ell Y_1)((\ell+1)!)^2\)를 얻었다. 원문의 서두는 \(Y_1\ge1\)로 적었지만 \(Y_1=1\)에서는 이 몫이 정의되지 않는다. 증명에 쓰는 정수차수 일반형은 \(Y_1\ge1\)도 허용하며 \(Y_2\le Y_1^k\)를 명시한다. |
| §2 식 (2), (3), 마지막 구간 | **SectionTwo**는 \(1\)부터 \(J+1\)까지 양 끝점이 각각 증가하는 \([P_j,Q_j]\subset[1,\infty)\), 두 간격 조건, \(1\le J\) 및 \(Q_J\le e^{\sqrt L}<Q_{J+1}\)을 담는다. 증가성 때문에 마지막 두 부등식은 원문의 최대 인덱스 조건을 이 유한 구간열에서 나타낸다. \(J+1\)의 데이터는 마지막 예외 주파수에서 식 (2)를 쓰는 데 필요하다. |
| §8의 합과 시간 범위 | **paperBlocks**는 \(1,\ldots,J\)를 사용하고, **sift**는 각 닫힌 소수 구간의 소인수 존재 여부를 계수에 곱한다. 외부 정리에는 \(T\le X\), \(P_1\)의 보조 하한, 구간의 개수 상한, 표본 개수 가정이 없다. \(0\le T<T_0\)이면 방향이 있는 적분이 0 이하이다. |

구간 가정이 동시에 성립하는 예도 손계산으로 확인할 수 있다. \(\eta=1/12\), \(w=\sqrt{\log X}\), \(J=1\)로 놓고 \([P_1,Q_1]=[e^{w/2},e^w]\), \([P_2,Q_2]=[e^{1000w},e^{1001w}]\)로 잡는다. 식 (2)의 좌변은 \(\log(1001w)/(w/2-1)\to0\)이고 식 (3)은 \((1000/48)w\ge 8w+16\log 2\)이므로 충분히 큰 \(X\)에 대해 둘 다 성립한다.

\(Y_1=1\)에서 나눗셈을 Lean의 전체 함수로 그대로 계산하면 \(\ell=0\)이 된다. 이 해석에는 직접적인 반례가 있다. \(Y_2=T=X\)로 놓고 \(a_1=1\), 나머지 계수를 0으로 택하면 \(A=1\)이므로 좌변은 \(2X\), 우변은 \(2C\)이다. 따라서 위의 정의역 구분은 모든 \(X\)에 대해 성립하는 원문 공식을 옮기는 데 필요하다. §8에서 사용하는 소수 구간은 이 특이점에 걸리지 않는다.

[§6 원문 p. 1034](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=20) · [Lemma 13 타입](Audit13.log) · [주 다항식과 체 조건](MR4SieveMask.lean) · [명제별 의미 대조 기록](statement-audit.jsonl)

## 두 입력이 만나는 곳

1. **혼합 평균제곱.** \(Q^k A\)의 \(n\)번째 계수를 순서 있는 소수 \(k\)개와 남은 인자의 곱으로 전개한다. 소수 구간에서 \(n\)을 나누는 서로 다른 소수의 개수가 \(d(n)\)이면 가능한 순서열은 \(d(n)^k\)개 이하이다. \(d^k\le k!\,3^d\)와
   \[
   \sum_{\substack{n\in S\\n\ge X}}\frac{9^{d(n)}}{n^2}
   \le \frac{2}{X}\prod_{p\in[Y_1,2Y_1]}\left(1+\frac{8}{p}\right)\le\frac{2e^{16}}{X}
   \]
   를 유한집합에서 증명하고 Dirichlet 다항식의 평균값 정리를 적용했다. 이로써 원문의 Shiu 인용을 대체하고 \((k!)^2\)와 정확한 길이 비 \(Y_1^k/Y_2\)를 보존한다. [계수 전개](MR4Convolution.lean) · [약수 꼬리](MR4Divisors.lean) · [혼합 평균값](MR4MixedMean.lean)
2. **정규 주파수.** 첫 구간은 기하급수를 합산한다. \(j\ge2\)에서는 현재 구간의 소수 다항식이 작고 앞 구간의 어떤 소수 다항식이 크다는 조건에 §6의 혼합 평균값을 쓴다. Ramaré 항등식에서 소수 제곱 인자와 곱 \(mp\)의 양 끝 오차를 포함시켰다. 구간별 오차를 \(j^{-2}\)로 합산하여 \(J\)에 균등한 상수를 얻었다. [Ramaré 분해 오차](MR4Decomposition.lean) · [첫 구간](MR4First.lean) · [§8.2](MR4RegularMain.lean) · [구간 합산](MR4Window.lean)
3. **예외 주파수.** 큰 소수합 부분에서는 3단계 Lemma 3을 증명한 가중합 상계 **weighted_saving**을 체 조건이 달린 여인자 다항식에 적용했다. 포함배제에서 생기는 \(2^J\)와 소수합의 이산 평균제곱을 함께 제어한다. 작은 소수합 부분에는 \((\log X)^{-100}\), 마지막 구간의 큰 값 표본 수 상계, Track A의 지수합 정리에서 유도한 정수 다항식 이산 평균제곱을 썼다. 그 결과 두 부분 모두에서 보조 소수 구간을 나누는 비용까지 지불하고 \(L^{-1/50}\)가 남는다. [가중합](MR4SieveMask.lean) · [큰 값](MR4LargeValues.lean) · [작은 값](MR4SmallValues.lean) · [정수 다항식 평균](MR4IntegerMean.lean)
4. **보조 소수 구간 제거와 전체 적분.** 보조 구간은 \([\exp(L^{47/48}),\exp(L/\log L)]\)이다. 이 구간의 소인수가 없는 계수에 보정된 Halász 정리와 Mertens 하계를 적용해 조화 질량 자체를 \(O(L^{-1/50})\)로 제어했다. 평행이동된 정수 격자를 한 칸 평균해 1-분리 표본의 추정을 가측 주파수 집합의 적분으로 옮겼다. 마지막으로 작은 \(P_1\), 첫 구간에 소수가 없는 경우, \(T>X\)도 포함시켰다. [조화 질량](MR4Rough.lean) · [격자 적분](MR4Grid.lean) · [예외 구간](MR4Window.lean) · [전 범위 결합](MR4Proposition.lean)

## 재현 및 검증

이번 실행의 Lean 소스 40개(단독 감사 모듈 포함)에서 `sorry`, `admit`, 신규 `axiom`은 0건이었다. 최종 명제에 남긴 미형식화 해석적 입력도 0개다. [명제·공리 대조](statement-audit.jsonl)

고정 환경은 Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`이다. 재현 스크립트는 입력 해시와 control-storage 캐시를 대조하고 새 실행 폴더에 39개 모듈을 빌드한다. 최종 감사 모듈에서 37개 정리 각각의 타입과 공리를 출력한다. nanoda에는 `propext`, `Classical.choice`, `Quot.sound`만 허용한다. [전체 타입·공리 출력](MR4Audit.log) · [검사 설정](kernel.json) · [전체 커널 로그](kernel.log) · [Lemma 13 단독 로그](kernel13.log) · [Proposition 1 단독 로그](kernel-proposition.log)

| nanoda 검사 대상 | 전이 의존 선언 수 | 결과 |
|---|---:|---|
| §6 Lemma 13 단독 | 54,524 | 오류 0 |
| §8 Proposition 1 단독 | 81,771 | 오류 0 |
| 37개 정리의 합집합 | 81,777 | 오류 0 |

새 재현 폴더에서 `verify.sh`가 종료 코드 0으로 끝났다. 전체 37개 정리와 Lemma 13 단독 검사의 타입·공리 출력, 두 증명 내보내기 파일, 커널 로그가 첫 실행과 바이트 단위로 일치했다. [전체 재빌드 커널 로그](../mr2016-stage4-replay.gexYXO/kernel.log) · [단독 재빌드 커널 로그](../mr2016-stage4-replay.gexYXO/kernel13.log) · [결과 해시](RESULTS.sha256)

Proposition 1만 내보낸 증명 파일에서도 §6의 **mixed_mean_exact**, 3단계의 **weighted_saving**, 2단계의 **section_eight_three**가 실제 정리 선언으로 들어 있음을 확인했다. 따라서 두 단계의 가중합·혼합 평균값을 이용하는 연결을 최종 정리 하나에서 추적할 수 있다. [의존 선언 대조](proof-paths.log)

단독 내보내기와 의존 선언 대조는 `verify.sh`가 새로 만든 재현 폴더에서 아래처럼 실행한다.

```sh
src=../mr2016-stage4.ivQRTH
cp "$src/kernel-proposition.json" .
sh env.sh sh -ec 'leanexport MR4Audit -- MR2016.proposition_one > proposition.ndjson && nanoda_bin kernel-proposition.json'
python3 "$src/proof-paths.py" proposition.ndjson
```

공식 PDF의 SHA-256은 `7e8c60df09683c4eb762d521e583cdabef70b5366bc98953159e471ebb02496a`이다. 위 표의 원문 의미 대조는 사람이 검토할 수 있는 판정으로 기록했다. Lean과 nanoda는 링크한 타입에 주어진 증명항을 검사한다.

## 기준 8

| 이번 실행의 판정 항목 | 결과 |
|---|---|
| ① 알려진 비자명 정리를 자급 증명으로 재증명했는가? | 예. MR2016 §6 Lemma 13과 §8 Proposition 1이다. |
| ② 알려진 최선 지수·상수·범위의 개선을 입증했는가? | 아니오. Proposition 1은 원문의 지수를 달성했다. |
| ③ 남은 미해결 명제가 RH·qRH급보다 약해졌는가? | 아니오. 이번 실행은 MR2016을 다뤘다. |
