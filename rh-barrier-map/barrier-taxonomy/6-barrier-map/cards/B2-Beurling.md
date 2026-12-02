# B2 · 연속·이산 Beurling 일반화 소수계

## 정확한 명제

**B2a.** 로그 좌표에서 연속이고 양인 밀도로부터 생기는 무원자·국소 유한 양의 소수 측도 $d\pi$가 존재한다. $d\Pi=\sum_{m\ge1}(x\mapsto x^m)_*d\pi/m$, $dN=\sum_{j\ge0}d\Pi^{*j}/j!$라 하자. 여기서 $*$는 곱셈 합성곱이며 $j=0$의 항은 $\delta_1$이다. **같은 측도에서** 모든 $x\ge1$에 대해 $N(x)=dN([1,x])=x/4+3/4$이고 모든 $\Re s>1$에서
$$
\int x^{-s}\,dN(x)
=\exp\!\left(\sum_{m\ge1}\frac{1}{m}\int x^{-ms}\,d\pi(x)\right)
=F(s),\qquad F(s)=\frac{s-3/4}{s-1}.
$$
지수 안 급수는 절대수렴하고, 유리형 연속 $F$는 $\rho=3/4$에서 해석적이며 $F(\rho)=0$이다.

**B2b.** 모든 $1/2<\theta<1$, $a>(4/e)(1-\theta)$에 대해 이산 일반화 소수계 $\mathcal P$와 $\kappa>0$가 존재한다. 중복도를 포함한 정수 개수는 $N_{\mathcal P}(x)=\kappa x+O(x^\theta)$이고, $\Re s>1$에서 $\zeta_{\mathcal P}(s)=\prod_{p\in\mathcal P}(1-p^{-s})^{-1}$이다. 그 연속은 $t\ge2$의 곡선 $\sigma=1-a/\log t$ 위에 무한히 많은 영점을 갖는다.

## 1차 출처·정리 번호

B2a의 정확한 밀도 구성과 결합식은 `B2.continuous_beurling_counterexample`에 있다. 연속 소수 측도와 실수 영점 예의 계보는 Diamond–Montgomery–Vorhauer, *Math. Ann.* 334 (2006), p. 4 정리 1 뒤 문단을 참조한다. B2b에 인용한 이산 구성은 같은 논문 정리 1(i)–(iii)다. [B2a 결합 정리](../../rmap-b2a.vJedXG/B2a.lean) · [DMV 원문](https://doi.org/10.1007/s00208-005-0638-2)

## 차단하는 논증 부류

B2a는 양의 오일러곱과 $N(x)=cx+O(\sqrt x)$만으로 열린 반띠 $1/2<\Re s<1$의 무영점성을 추론하는 단계를 반박한다. 실제 오차는 모든 $x\ge1$에서 $3/4$다. 이산성을 추가하더라도 B2b에서는 어떤 고정 폭 $\varepsilon>0$에 대해서나 임의로 높은 곳에 $\Re\rho>1-\varepsilon$인 영점이 생긴다. DMV의 계는 $\theta$에 따라 달라지므로 이산계의 $\theta=1/2$ 끝점은 이 정리에서 따라오지 않는다.

## 인증·문헌 범위

B2a의 소수 측도 생성, 오일러곱, 계수식, 영점을 하나의 로컬 정리로 인증했다. 엄격 검사 48,412개 선언. B2b의 이산화와 영점열은 문헌 인용이다. [B2a 영수증](../../rmap-b2a.vJedXG/RECEIPT.sha256) · [커널 로그](../../rmap-b2a.vJedXG/nanoda.log) · [증명·재현 기록](../../rmap-b2a.vJedXG/REPORT.md) · [B2b 상세 카드](../../rmap-b2-plan.eBgOn7/cards/B2b-DMV.md)
