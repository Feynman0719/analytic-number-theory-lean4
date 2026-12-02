# B1 · Davenport–Heilbronn 함수와 Epstein 제타함수

## 정확한 명제

$\phi=(1+\sqrt5)/2$, $\kappa_\pm=\pm\sqrt{1+\phi^2}-\phi$라 두자. $f_1,f_2$는 각각 $(1,\kappa_\pm,-\kappa_\pm,-1,0)$을 주기 5로 연장한 계수의 Dirichlet 급수와 $\Re s>1$에서 일치한다. 두 급수는 이 반평면에서 절대수렴한다.

- **B1a.** 두 전해석적 완성은 모든 $s\in\mathbb C$에서 $\xi_1(s)=\xi_1(1-s)$, $\xi_2(s)=-\xi_2(1-s)$를 만족한다. $c=2.30862+8.91836i$라 두면 $f_2(\rho)=0$, $\max(|\Re(\rho-c)|,|\Im(\rho-c)|)<1/32$, $\Re\rho>2$인 $\rho$가 존재한다.
- **B1b.** $f_1(\rho)=0$, $1/2<\Re\rho<1$인 $\rho$가 존재한다. 외부 위치 정리가 주는 실수부 구간은 $[0.761642,0.855392]$이다.
- **Epstein 사례.** $Q(m,n)=m^2+5n^2$와 $E(s,Q)=\sum_{(m,n)\ne(0,0)}Q(m,n)^{-s}$를 취한다. 모든 $1/2<\sigma_1<\sigma_2<1$에 대해 $\sigma_1<\Re s<\sigma_2$, $|\Im s|<T$에서 영점 수는 $c_Q(\sigma_1,\sigma_2)T+o(T)$이고 $c_Q>0$이다. 모든 $\sigma_2>1$에 대해 $(1,\sigma_2)$ 띠에서도 같은 양의 밀도 결론이 성립한다.

## 1차 출처·정리 번호

$f_2$ 상자 중심은 Balanzario–Sánchez-Ortiz (2007) 식 (8), p. 2048에서 왔다. $f_1$의 띠 내부 좌표는 Spira (1994) p. 747, $\Re\rho>1$의 높은 영점들은 Berzai 프리프린트 v2의 주정리와 표 1에 있다. Epstein 항목은 판별식 $-20$, 유수 2인 위 형식에 적용한 Lee 정리 1.3과 따름정리 4.2다. [Balanzario–Sánchez-Ortiz](https://doi.org/10.1090/S0025-5718-07-01999-0) · [Spira](https://doi.org/10.1090/S0025-5718-1994-1254148-8) · [Berzai v2](https://doi.org/10.5281/zenodo.23873855) · [Lee 원문](https://arxiv.org/pdf/1204.6297)

## 차단하는 논증 부류

반사 함수방정식과 절대수렴에서 오른쪽 반평면의 무영점성을 도출하면 $f_2$의 인증 상자에서 실패한다. 부호 $+1$을 요구하면 $f_1$의 문헌 결과가 해당한다. 두 DH 계수열 모두 서로소 $2,3$에서 $a(2)a(3)=-\kappa^2\ne a(6)=1$이므로 표준 오일러곱을 쓰는 단계에는 별도 가정이 들어간다. Epstein 사례는 급수의 항이 양수라는 가정을 추가해도 복소 영점이 생김을 보인다.

## 인증·문헌 범위

로컬 `RMap.plusFE`, `RMap.minusFE`, `RMap.f2_zero`가 B1a를 인증한다. 30항 절단과 꼬리 상계로 $|f_2(c)|<0.009$ 및 모든 $s\in\partial Q$에서 $|f_2(s)|>0.014$를 얻어 `BoxZero`를 적용했다. 열린 상자 안 존재까지이며 유일성·중복도는 열려 있다. 엄격 검사 57,279개 선언. B1b는 teal-sea의 외부 정리 `dh_zero_located`, Berzai v2와 Epstein은 문헌 근거다. [B1a 영수증](../../rmap-b1a.5L40e8/RECEIPT.sha256) · [커널 로그](../../rmap-b1a.5L40e8/nanoda.log) · [증명·재현 기록](../../rmap-b1a.5L40e8/REPORT.md) · [B1b 외부 정리와 고정 버전](../../rmap-map.u7c9xb/cards/B1-DH-Epstein.md)
