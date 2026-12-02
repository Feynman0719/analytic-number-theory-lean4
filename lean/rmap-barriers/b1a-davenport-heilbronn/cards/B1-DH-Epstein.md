# B1 장벽 카드 · Davenport–Heilbronn 함수

**명제.** $\phi=(1+\sqrt5)/2$, $\kappa_\pm=\pm\sqrt{1+\phi^2}-\phi$로 두고 $a_\kappa(n)$을 $(1,\kappa,-\kappa,-1,0)$의 주기 5 연장으로 둔다. $\kappa_+>0$, $\kappa_-=-1/\kappa_+$이다. $f_\kappa$는 $\Re s>1$에서 절대수렴하는 $\sum_{n\ge1}a_\kappa(n)n^{-s}$와 일치한다. $\xi_\kappa$는 전해석적이고 모든 $s\in\mathbb C$에서 $\xi_{\kappa_\pm}(s)=\pm\xi_{\kappa_\pm}(1-s)$이다. $c=2.30862+8.91836i$와 $Q=\{s:|\Re(s-c)|,|\Im(s-c)|\le1/32\}$에 대해 $\exists\rho\in Q^\circ,\ f_{\kappa_-}(\rho)=0\land 2<\Re\rho$. Lean의 정의명은 열린 상자가 `square`, 닫힌 상자가 `closedSquare`다. [계수와 완성](../DHModel.lean) · [급수 및 정규화의 일치](../Identification.lean) · [상자](../Square.lean)

**1차 출처.** Balanzario–Sánchez-Ortiz (2007)의 식 (8)과 p. 2048에 나오는 $f_2$의 첫 좌표로 상자 중심을 정했다. 증명 입력은 이 유리수 중심과 원시 급수의 계수다. Berzai v2의 $\kappa_+$ 고높이 결과는 문헌 근거로 유지한다. [Balanzario–Sánchez-Ortiz](https://doi.org/10.1090/S0025-5718-07-01999-0) · [이전 문헌 카드와 Berzai v2 기록](../../rmap-b1a-plan.IJ3oAF/cards/B1-DH-Epstein.md)

**차단하는 논증.** 전해석적 완성, 반사 부호 $-1$의 함수방정식, 오른쪽 반평면에서의 절대수렴을 모두 갖추고도 그 반평면 안에 영점이 생긴다. 반사 부호 $+1$을 명시적으로 필요로 하는 논증에는 $f_1$의 문헌 결과가 해당한다. $a(2)a(3)=-\kappa^2\ne1=a(6)$이므로 오일러곱에 의한 무영점성의 가정은 이 계수에서 깨진다.

**인증 범위.** 이번 로컬 인증은 두 전역 함수방정식과 $f_2$의 열린 상자 안 영점 존재까지다. 영점 수와 중복도는 정리의 결론에 포함되지 않는다. B1b는 $\kappa_+$의 임계띠 영점에 대한 외부 선행 결과로 기록한다. [B1b 정리와 버전](../../rmap-map.u7c9xb/cards/B1-DH-Epstein.md) · [외부 저장소 조사 범위](../../rmap-plan.pFOraX/B1-DH.md)
