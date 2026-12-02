# Matomäki–Radziwiłł 2016 · Theorem 1

**[신규 파일]** [TargetDraft.lean](TargetDraft.lean), [Ramare.lean](Ramare.lean), [RamareMean.lean](RamareMean.lean), [Distance.lean](Distance.lean), [Audit.lean](Audit.lean), 검증 설정·로그 및 이 계획.  
**[범위]** Theorem 1 전체 시그니처와 첫 마일스톤. §5의 Ramaré 항등식 및 소수 제곱 보정항의 적분 평균제곱, §3 거리 하계에 쓸 두 조화항 부등식을 형식화했다. 공개 정리 6개의 의존 선언 54,459개가 nanoda를 통과했다. 본정리의 증명은 열려 있다.  
**[재현 명령]** 프로젝트 루트에서 `sh .runs/mr2016-stage1.okFdnk/check.sh`. 새 로컬 실행 폴더에서 컴파일, 의존 선언 export, nanoda 검사를 순서대로 수행한다.

## 고정한 명제

곱셈성은 양의 서로소 정수에서, $f(1)=1$인 표준 정의를 쓴다. $|f(n)|\le1$은 모든 양의 정수에 적용한다. $f(0)$은 합이나 가설에 쓰이지 않는다. $C>1$을 $f,X,h,\delta$ **전에** 양화하며 원문이 허용한 $C'=20000$을 택했다. $X,h,\delta$는 실수이고 $2\le h\le X$, $\delta>0$이다. $I(a,b)=\sum_{\lceil a\rceil\le n\le\lfloor b\rfloor}f(n)$로 써서 두 끝점을 포함했다. 정수 $x\in[X,2X]$에 대해
$$
\left|I(x,x+h)/h-I(X,2X)/X\right|>
\delta+20000\log\log h/\log h
$$
인 경우를 세며 상계는 $CX((\log h)^{1/3}/(\delta^2 h^{\delta/25})+1/(\delta^2(\log X)^{1/50}))$이다. $X\ge2$이므로 이 구간의 정수를 자연수로 세어도 정확하다. 양 끝을 포함한 합을 항의 개수로 나누지 않고 각각 실수 $h,X$로 나눈다. [Annals 원문 pp. 1015–1016](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=1) · [목표 소스](TargetDraft.lean)

## 의존 DAG

번호는 증명할 단위다. ①·②·③·④의 출발점과 ⑤의 일반 Parseval 환원은 분리해 작업할 수 있다. ⑥에서 합쳐지고, ⑦에서 원문의 예외집합 상수가 결정된다.

|단계·원문|입력|출력과 상태|
|---|---|---|
|① 소인수 블록과 체, §2 식 (2)–(4), §3 Lemma 5, §9 식 (27)–(28)|$0<\eta<1/6$, 허용되는 $P_j,Q_j$, 소수 곱의 상계 및 상계체|블록마다 소인수가 있는 정수의 지시함수에 대한 포함배제, 누락 밀도 $\ll\sum_j\log P_j/\log Q_j$. §9의 수치상수에는 단순한 $O$보다 정밀한 식 (28) 앞의 상계가 필요하다. 미구현.|
|② 실수 곱셈적 함수와 위상, §3 Lemmas 1–4|Halász 평균값 정리, Granville–Soundararajan의 긴 구간 평균 변화 추정, 아래의 소수 조화합|$|t|\ge (\log X)^{1/16}$에서 가중 다항식 $R(1+it)$에 Lemma 3의 절약, $y\ge X/(\log X)^{1/5}$에서 짧은 평균과 긴 평균의 차 $O((\log X)^{-1/20})$. 거리의 유한합 부등식만 구현.|
|③ Dirichlet 다항식 평균과 큰 값, §4 Lemmas 6–11|분리 주파수, 쌍대성, ζ의 영점 부재와 매끄러운 소수 거듭제곱 합|일반 계수의 연속 평균은 캐시의 `Ingham.polynomial_mean`으로 커버된다. 이산 시점 평균, 큰 값의 개수, §8.3에 필요한 소수 지지 평균은 미구현. 아래에서 충분한 지수를 계산했다.|
|④ 블록별 곱으로 분해하고 모멘트 추정, §§5–6 Lemmas 12–13|소수 블록, $p\nmid m$에서 $a_{pm}=c_p b_m$, ③의 연속 평균|구현한 부분은 임의 창과 가중치의 정확한 Ramaré 분해, 반복 소수의 오차 지지·점별 상계·적분 추정. 남은 부분은 §5의 블록 끝점 오차 $1/H$, 블록 소수가 없는 항, §6의 가변 차수 모멘트이다.|
|⑤ 긴 구간과 짧은 구간의 제곱 차, §7 Lemma 14|임의 유계 계수, $1\le h_1\le h_2=X/(\log X)^{1/5}$, $A(s)=\sum_{X\le n\le4X}a_n n^{-s}$|저주파 $O((\log X)^{-2/15})$, $[(\log X)^{1/15},X/h_1]$ 적분, $T\ge X/h_1$인 dyadic 꼬리 적분의 상한. Perron 끝점·평활화·Parseval 미구현.|
|⑥ 체로 거른 주 다항식, §8 Prop. 1, 특히 §§8.1–8.4|①–④. 좋은 주파수는 ④의 곱 분해로, 예외 주파수는 ②·③의 점별 및 제곱평균 추정으로 제어|$F(s)=\sum_{X\le n\le2X,\,n\in S} f(n)n^{-s}$에 대해 $\int_{L^{1/15}}^T |F(1+it)|^2dt\ll(1+TQ_1/X)((\log Q_1)^{1/3}P_1^{-1/6+\eta}+L^{-1/50})$, $L=\log X$, $T\ge L^{1/15}$. 미구현.|
|⑦ Theorem 1, §2 Thm. 3의 필요 범위와 §9|①, ②, ⑤, ⑥. $f$와 상수함수 1에 체 평균을 각각 적용|제곱평균에서 예외집합으로 옮길 때 $\delta^{-2}$가 생긴다. $\eta=1/150$, 작은 $h$에서 $Q_1=h$, $P_1=\max(h^{\delta/4},(\log h)^{40/\eta})$로 잡으면 $(1/6-\eta)/4=1/25$. 큰 $h$는 원문의 두 번째 선택을 쓴다. 엄밀한 상수·바닥/천장·작은 매개변수 처리 포함, 초안만 구현.|
 
**끝점 주의.** §7의 다항식은 $4X$까지 간다. 블록 소인수 조건은 $2X$ 바깥에서도 정의한 다음 창을 곱하거나, 짧은 경우 $2X-h_2$를 넘는 시작점의 $O(h_2+1)$개를 오차로 처리해야 한다. $h>h_2$인 **전체 함수**에는 ②의 긴 구간 추정을 직접 적용할 수 있다. 정수 시작점과 실수 시작점의 차는 길이 1 안에서 각 끝점의 최대 한 항씩, 정규화 후 $O(1/h)$이다. 이 손실을 임계값에 흡수하거나 작은 $h$를 자명한 예외집합 상계로 처리하는 단계까지 ⑦에 포함한다.

## Track A의 영역으로 충분한 범위

**결정.** §8.3에 한해서는 Track A의 $3/4$ 지수로 충분하다. §3에서도 실수 계수라는 가설을 한 번 더 사용하면 $1/16$보다 큰 계수를 확보할 수 있다. 두 판단은 지수 비교와 다음에 증명할 해석 보조정리의 정확한 요구 강도에 관한 것이다. 소수합 보조정리 자체의 Lean 증명은 남아 있다. [원문 §§3–4, 8.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=11) · `short-interval-primes/VkGrowthPow.lean`

1. **공통으로 증명할 소수합.** $W$는 고정된 매끄러운 양의 실수축 compact-support 함수, $U\ge 3$은 주파수 및 Mellin 절단 높이를 덮는 변수다. $D_U=(\log U)^{3/4}(\log\log U)^3$로 쓴다(작은 $U$에서는 양의 상수를 더한다). 필요한 범위에서 $\sum_n \Lambda(n)n^{iu}W(n/B)$의 극점 기여 $B^{1+iu}\widehat W(1+iu)$를 뺀 뒤, 이동한 수직선의 오차를 $\ll_W B\exp(-c\log B/D_U)(\log U)^{O(1)}$로 잡는다. 절단 꼬리·수평변의 오차는 독립적으로 잡아 이보다 작게 만들거나 응용에서 따로 흡수한다. 예를 들어 $|u|\le X^A$일 때 $U=X^{A+2}$로 잡으면 지수 비교가 유지된다. 이동할 선은 캐시 폭의 고정 비율 안쪽이다. 여기에 필요한 $\zeta'/\zeta$의 국소 다항로그 상계, 낮은 높이에서 극점 분리, Mellin 역변환·잔여·꼬리의 균등성을 증명해야 한다. 로컬 `ShortPrimes.disc_log_bound` (`short-interval-primes/DiscBound.lean`)는 원판 안의 영점까지 유클리드 거리 하계를 받으므로, $F$를 스케일한 $(s-1)\zeta(s)$로 놓고 수평 방향의 VK 간격을 넣을 수 있다. 반면 `completed_disc_bound` (`short-interval-primes/ZetaDisc.lean`)는 모든 영점과의 **높이 차** 하계를 요구한다. 이것을 수직선 전체에 그대로 적용할 수 없다.
2. **§8.3 소수 지지 평균.** $L=\log X$, $\log P=L^{47/48}$이고 실제 소수 블록의 길이 척도 $B\ge P$이다. Mellin 이동에서 얻는 감쇠는 $\exp(-L^{11/48-o(1)})$이다. $47/48-3/4=11/48$이며 $11/48>1/5>1/48$이다. 따라서 큰 값 집합 크기 $\exp(L^{1/48+o(1)})$와 다항로그 손실을 흡수한다. 쌍대 Gram 행렬의 극점항은 $\widehat W(1+i(t-t'))$의 급감과 시점의 1-분리를 함께 써서 각 행의 절댓값 합을 $O(1)$로 제한한다. 전체 Lemma 11의 $2/3+\varepsilon$ 지수를 재현할 필요는 없다.
3. **§3 실수 함수의 거리.** $L=\log x$, $y=\exp(L^{49/64})$라 둔다. $1\le|\alpha|\le x^A$에서 $k=2,4$ 각각에 대해 $\sum_{y<p\le x}\cos(k\alpha\log p)/p=O_A(1)$이면 충분하다. 위 1의 소수합을 매끄러운 dyadic 분할로 더하고 소수 거듭제곱을 제거하는 경로다. 최저 블록에서 $\log y/D_U=L^{1/64-o(1)}$. 두 끝의 불완전 블록은 절댓값으로 $O(1)$이고, 극점 기여를 합친 적분 $\int_y^x v^{ik\alpha-1}/\log v\,dv$는 부분적분으로 $O(1/(|\alpha|\log y))$이다. 이 두 조화합과 Mertens 상계를 전제로 하는 **수학적 함의**는 다음과 같다.
   
   $|v|\le1$이면 $1-v\cos u\ge 19/64-(5/16)\cos(2u)+(1/64)\cos(4u)$. 이는 $z=|\cos u|$에서 $1-z-(1-z^2)/2-(1-z^2)^2/8=(1-z)^3(3+z)/8\ge0$이기 때문이다. 이 점별식과 그 유한 가중합은 [Distance.lean](Distance.lean)에서 증명했다. 따라서 $D(f,n^{i\alpha};x)^2\ge (19/64)(1-49/64)\log\log x-O_A(1)=(285/4096)\log\log x-O_A(1)$. $1/16=256/4096$이므로 Halász의 $M e^{-M}$에서 생기는 $\log\log x$까지 흡수할 여유가 있다. Lemma 3의 최소화 구간은 $T_0$를 $(\log x)^{1/16}$의 작은 고정 배수로 택해 $|t+t_0|\ge1$을 확보한다. 이 계산은 위 소수 조화합의 증명과 Halász 정리의 구현을 대체하지 않는다.
4. **캐시의 용도.** `FiniteMean` (`ingham-zero-density/stages1-5/.../FiniteMean.lean`)은 이번에 실제 import했다. `SharpMean` (`ingham-zero-density/stages1-5/.../SharpMean.lean`)의 `rectangle_means`는 특정 mollifier와 remainder를 추정하므로 일반 $a_n$에 그대로 대입할 수 없다. ⑤의 절단 극한에서 해당 계수일 때만 적용할 수 있고, 일반 경우에는 유한 다항식 근사와 별도 지배함수가 필요하다. Track A는 위 1의 ζ 영역에 쓴다. 이번 산술 모듈은 이를 가설로 받지 않는다.

## 첫 핵심 엔진과 원문 식 (16)의 보정

$P$를 유한 소수 집합, $d(n)=\#\{p\in P:p\mid n\}$라 두면 $d(n)>0$인 정수 하나에 대응하는 정확한 가중치의 합은 $\sum_{p\in P,\,p\mid n}1/d(n)=1$이다. §5 식 (16)에 인쇄된 $1/(d(n/p)+1)$은 $p^2\nmid n$에서 이 가중치와 같다. $P=\{2\},n=4$에서 인쇄된 항은 $1/2$이고 누락된 무소인수 항은 0이다. 이 예는 **중간 등식**의 문제다. Theorem 1의 명제에는 수정을 가하지 않았다. [원문 식 (16), p. 1033](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=19)

* `ramare_window`는 임의 유한 창 $S$와 복소 가중치 $w$에 대해 무소인수 항, 소수 우선 이중합, 반복 소수 보정항으로 정확하게 분해한다. $n=pm$일 때 보정항의 한 계수는 $p\mid m$에서 $a_n/d(n)-c_pb_m/(d(m)+1)$이고 나머지에서 0이다. $p\nmid m$에서만 $a_{pm}=c_pb_m$를 요구하므로 완전곱셈성을 가정하지 않는다. `correction_sum_eq`는 이중합을 $\sum_n w_n E(n)$으로 되돌린다.
* $p^2\nmid n$이 모든 블록 소수에 성립하면 $E(n)=0$. 세 계수열이 1 이하이면 $|E(n)|\le2$이다. 반복 소수가 많더라도 각 항을 $2/d(n)$으로 제어하기 때문이다. [Ramare.lean](Ramare.lean)
* `ramare_square_mean`은 양의 정수 $X$, 소수 집합 $P\subset(k,Q)$, $H\le V$에서 $X\le n\le2X$인 오차 계수에 대해
  $$
  \int_H^V\left|\sum_{X\le n\le2X}\frac{E(n)}{n}\exp(-it\log n)\right|^2dt
  \le (V-H+2CX)\frac{16}{X(k+1)}
  $$
  을 준다. $C$는 모든 데이터에 공통이다. $n\le2X$의 반복 소수 지지는 $\sum_{p\in P}\lfloor2X/p^2\rfloor$개 이하이고, 이를 고정 Mathlib의 역제곱 꼬리 상계 및 `Ingham.polynomial_mean`과 결합했다. 따라서 §5에서 필요한 반복 소수 오차의 $O((1+T/X)/P_{\min})$ 규모까지 구현했다. 실수 dyadic 끝점과 정수 cutoff 사이의 조정, Lemma 12의 다른 두 오차 항은 남아 있다. [RamareMean.lean](RamareMean.lean)

## 컴파일과 독립 커널 검증

Lean 4.36.0 (611c117b), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. 타깃과 증명 모듈을 각각 `-DwarningAsError=true`로 컴파일했다. 초안은 목표 선언에만 `set_option warn.sorry false in`을 적용했다. 아래 결과에는 초안의 `sorryAx`가 그대로 표시된다. [환경](lean-version.txt) · [실제 target.log](target.log)

**목표의 `#check @theorem_1` 및 공리 출력**

```text
theorem_1 : ∃ C,
  1 < C ∧
    ∀ (f : ℕ → ℝ),
      f 1 = 1 →
        (∀ (m n : ℕ), 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n) →
          (∀ (n : ℕ), 0 < n → |f n| ≤ 1) →
            ∀ (X h δ : ℝ),
              2 ≤ h →
                h ≤ X →
                  0 < δ →
                    ↑(exceptions f X h δ).card ≤
                      C * X * (Real.log h ^ (1 / 3) / (δ ^ 2 * h ^ (δ / 25)) + 1 / (δ ^ 2 * Real.log X ^ (1 / 50)))
'MR2016.theorem_1' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

**검사한 증명과 전이 공리**

```text
'MR2016.ramare_window' depends on axioms: [propext, Classical.choice, Quot.sound]
'MR2016.correction_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MR2016.squareRemainder_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MR2016.norm_squareRemainder_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MR2016.ramare_square_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'MR2016.distance_block' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`leanexport`의 루트는 위 여섯 선언이다. `Audit.lean`은 증명 모듈만 import한다. nanoda가 표준 세 공리 외의 공리에 오류를 내도록 설정하고 동일 export를 검사했다. **Checked 54459 declarations with no errors**는 루트들의 전이 의존 합집합 개수다. [검사 로그](kernel.log) · [kernel 설정](kernel.json) · [export 및 소스 SHA-256](SOURCE.sha256)

**남은 첫 해석적 입력**은 Track A 폭의 안쪽에서 평활화한 von Mangoldt 합의 균등한 Mellin 이동 상계다. 이를 구현하면 하나의 입력을 §3의 두 조화합과 §8.3의 소수 지지 Gram 행렬 양쪽에 적용할 수 있다. 본정리 완결 판정에는 나머지 DAG를 닫고 초안 한 곳을 증명으로 바꾼 뒤, 본정리 자체를 새 export의 루트로 지정해 세 공리 검사와 nanoda를 다시 통과해야 한다.

별도 빈 폴더에서 [재현 스크립트](check.sh)를 실행했다. 빌드와 nanoda가 다시 성공했으며 선언 수는 54,459개로 일치했다. [재현 실행 로그](replay.log) · [별도 커널 로그](../mr2016-replay.oHGkh4/kernel.log)
