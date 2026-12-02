# Deep-Chain 8 · 레벨 1 정칙 첨점형식 가족으로 제타 영점을 검출할 수 있는가

**판정.** 요청한 두 부호 논증에는 엄밀한 장벽이 있다. 첫째, 고정 \(1/2<\beta<1\), \(t\in\mathbb R\), \(N=\lfloor k^\theta\rfloor\), \(0<\theta<1\)에서 두 증폭기 모두 개별 무게 \(k\)의 \(\liminf\mathcal Q_k\)가 명시적인 양수 이상이다. 무게를 평활 평균하면 \(N=\lfloor K^\theta\rfloor\), \(0<\theta<1\) 전체에서 그 양수가 정확한 극한이다. 둘째, 고정 \(s\), \(1/2<\Re s<1\)에서 \(R_k(s;1)\)의 주항은 \(\zeta(s)\zeta(2s)\)이며 **오차에도 \(\zeta(s)\)가 정확히 인수로 남는다**. 어느 계산에도 RH·qRH·GRH를 쓰지 않는다.

| 진전 척도 | 예/아니오 | 범위 |
|---|---|---|
| RH 본체 돌파 | 아니오 | 임계선 밖의 어떤 영역도 새로 배제하지 못했다. |
| Hard Wall 증명 | 예 | 지정된 두 감쇠 증폭기의 부호 검사, 고정 무게의 공통 인수, 비음수 계수의 실축 Landau 논증에 한정한다. |
| 무조건 신규 부산물 가치 | 아니오 | 하한·극한 및 유한 반례는 검산·형식화 과제로 쓸 수 있다. 알려진 Petersson 모멘트 이론을 넘는 최선 상계 또는 우선권의 근거는 없다. |

프로젝트 추가 척도도 ① 독립 재증명 아니오, ② 최선 상계 개선 아니오, ③ RH보다 약한 미해결 명제로의 실질 축소 아니오다. 문헌 정리를 사용하는 손증명과 수치 검산으로 마감했다. Lean·nanoda 인증은 수행하지 않았다.

### 착수 대조 및 범위

1. Kohnen–Zagier의 주정리에서 레벨 1, 기본 판별식 \(D=1\), 부호 \(+1\)을 택하면 중심값 비음수성이 나온다. [원문](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF01389166/fulltext.pdf)
2. Balkanova–Frolenkov 정리 3.1은 개별 무게의 비튼 1차 모멘트, 정리 1.1은 평활 무게 평균에서 정규화 오차 \(O_\epsilon(\ell^{1/2+\epsilon}/K^2)\)를 준다. [Acta Arith. 181](https://www.impan.pl/shop/en/publication/transaction/download/product/111329)
3. 대칭제곱의 동일 조화 가중치·Petersson 정규화는 (2.8), (2.12), 정리 2.1에 있다. 대칭제곱 임계점의 개별·평균 무게 공식도 선행 결과다. [JEMS](https://ems.press/content/serial-article-files/32542?nt=1) · [Algebra & Number Theory](https://msp.org/ant/2018/12-1/ant-v12-n1-p02-s.pdf)
4. 7개 Lean 저장소의 고정 Git 트리에서 관련 파일명을 조사했다. 관련 이름은 Mathlib·smccolm·openai/math·LeanEval에서 확인했다. 내용·정리 동치까지 조사하지 않아 미형식화 우선권을 주장할 수 없다. 커밋과 결과는 `survey.log`에 있다.
5. 이번 대상은 \(k\to\infty\)인 정칙 첨점형식 가족이다. \(Q_k\ge0\), \(R_k(\rho)=0\)는 실제 제타 영점에 함께 성립할 수 있다. DH·Beurling·열섭동에는 동일한 레벨 1 Hecke 인수분해가 주어지지 않으며, 평균제곱 부호만으로 \(\zeta\)의 비소멸을 얻는 독립 부등식도 없다. 이미 지정된 연쇄의 장벽만 검사했다.

## 1. 중심값으로 가중한 이차형식

무게는 \(4\mid k\), \(k\ge12\), \(a_f(1)=1\), \(\lambda_f(n)=a_f(n)n^{-(k-1)/2}\)로 고정한다. \(\sum_f^{\rm h}\)는 \(\omega_f=\Gamma(k-1)/((4\pi)^{k-1}\langle f,f\rangle)\)를 한 번 곱한다. \(S(m,n;c)=\sum_{u\bmod c}^{*} e((mu+n\bar u)/c)\), \(e(x)=e^{2\pi ix}\)이다. \(J\)는 제1종 Bessel 함수다.

### 1.1 대각항이 양정치인 정확한 조건

\(f(iy)y^{k/2}\)의 Mellin 적분을 \(y=1\)에서 나누고 \(y\mapsto1/y\)를 쓰면
\[
 L(1/2,f)=2\sum_{r\ge1}\lambda_f(r)V_k(r)/\sqrt r,\qquad
 V_k(r)=\frac{\Gamma(k/2,2\pi r)}{\Gamma(k/2)}
       =e^{-2\pi r}\sum_{j=0}^{k/2-1}(2\pi r)^j/j!.
\tag{1}
\]
도체의 상수를 포함하면 전이는 \(r\simeq k/(4\pi)\)다. 다음 식들은 이 특정 분할의 대각·비대각이다. \(\mathcal P_k(a,b)=2\pi i^{-k}\sum_{c\ge1}S(a,b;c)J_{k-1}(4\pi\sqrt{ab}/c)/c\), \(T_k(\ell)=\sum_f^{\rm h}L(1/2,f)\lambda_f(\ell)\)로 두면 Hecke 관계와 Petersson 공식은
\[
\begin{aligned}
 T_k(\ell)&=2V_k(\ell)/\sqrt\ell+
       2\sum_r V_k(r)\mathcal P_k(r,\ell)/\sqrt r,\\
 \mathcal Q_k(x)&=\sum_{m,n\le N}x_m\bar x_n\sum_{d\mid(m,n)}T_k(mn/d^2)
                 =D_k(x)+O_k(x).
\end{aligned}\tag{2}
\]
여기서 \(O_k\)는 수치와 부호를 갖는 비대각 이차형식이다. 고정 \(\ell,k\)에서 \(c\)합은 절대수렴하고 \(r\)의 지수 꼬리가 합을 정당화한다.

\(V=1\)로 둔 절반의 대각 행렬을 \(K_N(m,n)=\sigma_1((m,n))/\sqrt{mn}\)라 하면
\[
 K_N=B^*B,\quad B_{dn}=\sqrt{d/n}\,{\bf1}_{d\mid n},\quad
 (B^{-1})_{dn}=\sqrt{d/n}\,\mu(n/d){\bf1}_{d\mid n}.
\tag{3}
\]
마지막 등식은 약수에 대한 Möbius 반전이다. 대각이 1인 삼각행렬이어서 \(\det K_N=1\)이다. \((U_r x)_d=x_{rd}\)를 \(rd>N\)에서 0으로 연장하면 \(\|U_r\|\le1\), \(B^{-1}=\sum_{r\le N}\mu(r)U_r/\sqrt r\)이다. 따라서
\[
 \lambda_{\min}(K_N)\ \ge\ \Big(\sum_{r\le N}|\mu(r)|/\sqrt r\Big)^{-2}
 \ \ge\ (4N)^{-1}.
\tag{4}
\]
전체 \(\mathcal Q_k\)는 중심값 양성성으로 모든 \(N,x\)에서 준양정치다. \(\operatorname{rank}\mathcal Q_k\le\dim S_k\)이므로 큰 \(N\)에서 (4)를 전체 행렬에 그대로 적용하면 틀린다. 실제 \(D_k\) 자체도 음수가 될 수 있다. \(k=36\), 지지 \(n=(1,2,4,8,16)\), 계수 \((2,-3,3,-3,2)\)에 대해 (1)–(2)의 유한 합을 55자리 구간 연산하면
\[
 -3.255<D_{36}(x)=-3.25410263785028396438\ldots<-3.254,\qquad
 \mathcal Q_{36}(x)\simeq 0.304049548695416 .
\tag{5}
\]
첫 번째 부호는 구간으로 감쌌다. 두 번째 수는 직접 스펙트럼 계산이고 그 비음수성에는 별도의 정리가 있다.

### 1.2 개별 무게의 짧은 길이와 긴 길이

고정 \(\delta>0\)에 대해 \(\ell\le k^{1-\delta}\)면 \(T_k(\ell)=2/\sqrt\ell+O_\delta(e^{-c_\delta k})\)이다. (1)에서 \(1-V_k(\ell)\)는 평균 \(2\pi\ell\)인 Poisson 변수의 상측 꼬리여서 지수적으로 작다. \(r\le k\)에서 \(x=4\pi\sqrt{r\ell}/c\ll k^{1-\delta/2}/c\), \(|J_\nu(x)|\le (x/2)^\nu/\Gamma(\nu+1)\), \(|S|\le c\)와 \(\sum c^{-\nu}\)를 적용한다. \(r>k\)에서 \(V_k(r)\ll e^{-c r}\)이고 \(|\mathcal P_k(r,\ell)|\le1+\tau(r)\tau(\ell)\sum_f^{\rm h}1\)이다. 마지막 조화 질량은 \((1,1)\) Petersson 공식으로 \(1+O(e^{-ck})\)다. 이로써 두 꼬리를 모두 제어한다.
\[
 N\le k^{1/2-\epsilon}\quad\Longrightarrow\quad
 \|D_k-2K_N\|_{\rm op}+\|O_k\|_{\rm op}\ll_\epsilon e^{-c_\epsilon k}.
\tag{6}
\]
행렬 원소에서 생기는 약수 개수와 행렬 차원의 다항 인자는 상수 \(c_\epsilon>0\)를 줄이면 흡수된다. \(N\)이 \(\sqrt k\)를 넘으면 \(d=c=1,\ m,n\asymp N,\ r\asymp k\)에서 Bessel 인자가 차수에 도달할 수 있다. 이는 (6)의 증명에 쓰인 작은 인자 추정의 문턱이다. 모든 \(x\)에 대한 상쇄나 부호 반전이 이 문턱에서 일어난다는 뜻으로 사용할 수 없다.

**긴 길이에서의 양의 하한.** \(s=\beta+it,\ 1/2<\beta<1\) 고정, \(h=\mu\) 또는 \(\Lambda\), \(x_n=h(n)n^{-s}\), \(x^{(N)}=x{\bf1}_{n\le N}\)라 하자. \(N=\lfloor k^\theta\rfloor,\ 0<\theta<1\)로 두면
\[
 D_k(x^{(N)})\longrightarrow 2C_h(s),\qquad
 \liminf_{4\mid k\to\infty}\mathcal Q_k(x^{(N)})\ \ge\ 2C_h(s)>0,\qquad
 \liminf O_k(x^{(N)})\ge0 .
\tag{7}
\]
여기서 \(z=s+1/2\),
\[
\begin{aligned}
 C_h(s)&=\sum_{d\ge1} d\,\Big|\sum_{d\mid n} h(n)n^{-z}\Big|^2,\\
 C_\mu(s)&=|\zeta(z)|^{-2}\prod_p\left(1+\frac{p^{-2\beta}}{|1-p^{-z}|^2}\right),\\
 C_\Lambda(s)&=|\zeta'(z)/\zeta(z)|^2+
       \sum_p\frac{(\log p)^2 p^{-2\beta}}{(1-p^{-2\beta})|1-p^{-z}|^2}.
\end{aligned}\tag{8}
\]
특히 영점 검출을 시도한 \(s\)에서 오른쪽으로 \(1/2\) 이동한 절대수렴 영역의 Euler 곱이 나타난다. \(\mu\)에서는 제곱인수가 없는 \(d\)에 대해서만 내부 합이 \(\mu(d)d^{-z}\zeta(z)^{-1}\prod_{p\mid d}(1-p^{-z})^{-1}\)이다. \(\Lambda\)에서는 \(d=1,p^a\)만 남고 \(p^a\)의 합이 \((\log p)p^{-az}/(1-p^{-z})\)이다. 이로부터 (8)과 엄격한 양수가 따른다.

증명은 \(|h(n)|\le1+\log n\)에서 출발한다. 절댓값을 씌운 삼중 합은 \(\sum_d d(\sum_{d\mid n}|x_n|/\sqrt n)^2\ll_\beta\sum_d d^{-2\beta}(1+\log d)^2<\infty\)이다. \(0\le V_k\le1\)과 지배수렴이 \(D_k\)의 극한을 준다. 고정 유한 지지 \(y\)에 대해서는 혼합형식의 모든 \(\ell\le(\max\operatorname{supp}y)N\le k^{1-\delta}\)에서 (6) 직전의 1차 모멘트 추정이 적용된다. 따라서 \(\mathcal Q_k(x^{(N)},y)\to2\langle Bx,By\rangle\), \(\mathcal Q_k(y)\to2\|By\|^2\)다. 양성 형식의 Cauchy–Schwarz로 \(\liminf\mathcal Q_k(x^{(N)})\ge 2|\langle Bx,By\rangle|^2/\|By\|^2\). 이제 \(y=x^{(M)}\), 이어서 \(M\to\infty\)를 취하면 같은 지배수렴이 (7)을 준다. \(\beta=1/2\)는 이 증명의 범위 밖이다.

**평활 평균에서는 등호까지 얻는다.** \(h_0\ge0\)를 \((0,\infty)\)의 고정 비영 매끄러운 콤팩트 지지 함수로 두고, \(4\mid k\)의 \(h_0(k/K)\) 가중합을 질량으로 나눈 평균을 \(\mathbb E_K\)로 쓴다. 같은 평균 안에서는 모든 \(k\)에 공통으로 \(N=\lfloor K^\theta\rfloor\)를 쓴다. Balkanova–Frolenkov 정리 1.1의 질량은 \(K\int h_0/4+O_A(K^{-A})\)이다. 이를 (2)에 대입하면
\[
 \mathbb E_K\mathcal Q_k(x^{(N)})=
 2K_N[x^{(N)}]+O_{\eta,h_0,s}\big(K^{-2}N^{3-2\beta+\eta}\big)+O_A(K^{-A}).
\tag{9}
\]
실제로 각 \(\ell=mn/d^2\)의 정규화 오차는 \(\ll_\epsilon K^{-2}\ell^{1/2+\epsilon}\). \(\sum_{d\mid(m,n)} d^{-1-2\epsilon}\le\zeta(1+2\epsilon)\)와 \((\sum_{n\le N} n^{1/2-\beta+\epsilon}(1+\log n))^2\)를 쓰고 \(\epsilon\)을 \(\eta\)에 맞추면 된다. \(0<\theta<1\)이면 \(\eta>0\)를 작게 골라 오차가 0이 된다. 이에 따라 평균은 정확히 \(2C_h(s)\)로 수렴한다. 개별 \(k\)의 긴 길이에서 \(\mathcal Q_k\)의 상극한까지 같은 값이라고 주장하지 않는다. [원 정리 1.1](https://www.impan.pl/shop/en/publication/transaction/download/product/111329)

### 1.3 실수 예외영점과의 대조

Iwaniec–Sarnak의 50% 결과 및 예외영점 함의는 가족·부호·중심값의 **크기 하한을 갖춘** 비소멸률을 사용한다. 예외영점은 실원시 Dirichlet 문자의 실수 영점이다. 실수축의 \(\zeta(\sigma)\) 자체는 \(0<\sigma<1\)에서 교대급수 \((1-2^{1-\sigma})\zeta(\sigma)>0\)로 이미 비영이다. 여기서의 복소 위상은 \(e^{-it\log(m/n)}\)이며 Hecke 곱을 거친 \(\ell=mn/d^2\)와 동일한 변수의 위상이 아니다. 따라서 \(\gamma\ne0\)이면 모든 Kloosterman 항이 저절로 상쇄된다는 결론은 나오지 않는다. 실제 (7)–(9)는 \(\zeta(s)\)의 영점 여부에 관계없이 성립한다. 이 두 통계로 예외영점 메커니즘을 일반 복소 영점에 이전할 수 없다는 것이 판정 범위다. [Iwaniec–Sarnak 원 논문](https://collaborate.princeton.edu/en/publications/the-non-vanishing-of-central-values-of-automorphic-l-functions-an/) · [정리 3·명제 16의 적용 조건을 대조한 문헌](https://www.impan.pl/shop/en/publication/transaction/download/product/111329)


## 2. Rankin–Selberg 가족 평균의 잔차

### 2.1 정확한 전개와 수렴 경계

\(A_{k,w}=R_k(s;w)/\zeta(2s)\), \(B_{k,w}(s)=\sum_f^{\rm h}w_f L(s,\mathrm{Sym}^2 f)\)로 두자. 자명한 중심문자와 단위적 정규화에서 국소 Satake 인자들을 곱하면
\[
 R_k(s;w)=\zeta(s)B_{k,w}(s),\qquad
 A_{k,w}(s)=\sum_{n\ge1} n^{-s}\sum_f^{\rm h}w_f\lambda_f(n)^2
 \quad(\sigma=\Re s>1).
\tag{10}
\]
첫 등식은 유리형 접속 후에도 성립한다. 레벨 1 대칭제곱 \(L\)은 전해석적이다. \(\sigma>1/2\)에서 \(\zeta(2s)\ne0\)는 절대수렴 Euler 곱으로 충분하다. [대칭제곱 함수방정식과 정규화](https://www.acadsci.fi/mathematica/Vol26/iwaniec.pdf)

* \(w=1\)이면 \(A_{k,1}=\zeta(s)+E_k(s)\), \(E_k(s)=\sum_{n\ge1}\mathcal P_k(n,n)n^{-s}\). 여기서 먼저 \(c\)합을 계산하고 \(n\)을 합산한다. Deligne 상계 \(|\lambda_f(n)|\le\tau(n)\)와 유한한 조화 질량이 이 순서의 \(\sigma>1\) 절대수렴을 준다. 무제한 이중 절대수렴을 전제하지 않는다.
* 고정된 유한 Hecke 가중치 \(w_f=\sum_a b_a\lambda_f(a)\)에서는 \(\lambda_f(n)^2=\sum_{j\mid n}\lambda_f(j^2)\)이므로
\[
 A_{k,w}(s)=\zeta(s)\sum_{a=b^2} b_a b^{-s}
   +\sum_{n\ge1} n^{-s}\sum_{a} b_a\sum_{j\mid n}\mathcal P_k(a,j^2).
\tag{11}
\]
아래 첨자 \(a=b^2\)는 \(a\)가 완전제곱일 때 양의 \(b\)만 취한다. 특히 \(M(f)=\lambda_f(2)\)로 택한 요청의 비상수 가중치 \(|M|^2=1+\lambda_f(4)\)에서는 주항이 \(\zeta(s)(1+2^{-s})\)다. 식 (11)의 두 번째 급수도 먼저 \(c\)를 합산한다.
* 중심값 가중치까지 같은 표기로 전개하면 \(a_{k,L}(n)=\sum_{j\mid n}T_k(j^2)\). (2)를 넣어 얻는 정확한 대각은 \(\sum_{j\mid n}2 V_k(j^2)/j\)이고 비대각은 \(\sum_{j\mid n}2\sum_r V_k(r)\mathcal P_k(r,j^2)/\sqrt r\)다. 고정 \(n\)에서는 \(a_{k,L}(n)\to2\sum_{j\mid n}1/j\). \(\sum^{\rm h}_f L(1/2,f)=T_k(1)=O(1)\), 중심값 양성성 및 Deligne 상계로 \(|a_{k,L}(n)|\ll\tau(n)^2\)이다. 따라서 \(\sigma>1\)에서는 \(A_{k,L}(s)\to2\zeta(s)\zeta(s+1)\)이다. 임계띠에서의 개별 무게 정량식은 아래에 요청된 선택지 \(|M|^2\)로 증명한다.

잔차의 극점은 직접 계산할 수 있다. \(\omega_f=12\zeta(2)/[(k-1)L(1,\mathrm{Sym}^2 f)]\)이므로
\[
 {\rm Res}_{s=1}E_k(s)=\frac{12\dim S_k}{k-1}-1\ne0,
 \qquad
 E_k(s)=\zeta(s)\left(\frac{B_{k,1}(s)}{\zeta(2s)}-1\right).
\tag{12}
\]
\(4\mid k\)이므로 \(12\dim S_k\)와 \(k-1\)은 같을 수 없다. (12)의 극점과 위의 절대수렴을 합치면 \(E_k\)의 \(n\)-급수의 **절대수렴 가로좌표가 정확히 1**이다. \(s=1\)에 단순극이 있으므로 \(1\)의 왼쪽 반평면까지 수렴하는 Dirichlet 급수일 수도 없다. 영점에 원래 급수를 직접 대입하는 계산은 정당화되지 않는다. \(\dim S_k=\lfloor k/12\rfloor\)인 이 무게들에서 유수는 \(O(1/k)\)이고 각 유한 \(k\)에는 사라지지 않는다. [조화 가중치 (2.12)](https://ems.press/content/serial-article-files/32542?nt=1)

### 2.2 고정 \(s\)에서의 무게 극한과 오차

다음 추정은 \(s\)를 고정하고 \(k\to\infty\)로 보내는 것이다. 높이와 무게를 동시에 보내는 균등성은 필요하지 않다. 고정 양의 정수 \(a\), \(1/2<\sigma<1\)에 대해
\[
 \sum_f^{\rm h}\lambda_f(a)L(s,\mathrm{Sym}^2 f)
 ={\bf1}_{a=b^2}\,b^{-s}\zeta(2s)
     +O_{a,s,\epsilon}(k^{1/2-\sigma+\epsilon}).
\tag{13}
\]
완전제곱이 없으면 우변 첫 항을 0으로 읽는다. 부호 있는 Petersson 합에 추가 산술 상쇄를 가정하지 않고 다음과 같이 증명할 수 있다.

1. \(\Gamma_{\mathbb R}(z)=\pi^{-z/2}\Gamma(z/2)\), \(G_k(s)=\Gamma_{\mathbb R}(s+1)\Gamma_{\mathbb R}(s+k-1)\Gamma_{\mathbb R}(s+k)\)라 두면 \(G_k(s)L(s,\mathrm{Sym}^2 f)\)의 함수방정식은 \(s\leftrightarrow1-s\), 부호 \(+1\)이다. Dirichlet 계수는 \(\sum_{d^2n=m}\lambda_f(n^2)\)이다. 표준 쌍대합은 \(v=s,1-s\)의 두 합
\[
 \sum_{d,n\ge1}(d^2n)^{-v}\lambda_f(n^2)V_v(d^2n),\qquad
 V_v(y)=\frac1{2\pi i}\int_{(A)}
     e^{u^2}\frac{G_k(v+u)}{G_k(v)}\,y^{-u}\frac{du}{u}
\]
에 각각 \(1,X=G_k(1-s)/G_k(s)\)를 곱한 것이다. 이는 \(u\) 적분선 이동과 전체 완성함수의 함수방정식으로 얻는다. Stirling으로 \( |X|\ll_s k^{1-2\sigma}\), \(V_v(y)\ll_{A,s}(1+y/k)^{-A}\). \(y\le k\)에서 \(V_s(y)=1+O((y/k)^\eta)\), \(\sigma-1/2<\eta<1+\sigma\)이다. 이 범위에서는 왼쪽 이동 때 \(u=0\)만 지난다. \(V_{1-s}\)도 \(y\le k\)에서 유계다. [감마 인자·대칭제곱 급수](https://www.acadsci.fi/mathematica/Vol26/iwaniec.pdf)
2. Petersson의 대각은 \(a=n^2\)에서만 남는다. \(n=b\) 고정일 때 원합의 \(d\)를 \(\sqrt{k/b}\)에서 나눠 위 추정을 적용하면 \(b^{-s}\zeta(2s)+O_{a,s}(k^{1/2-\sigma})\)이다. 쌍대 대각은 \(\ll_{a,s}|X|\, k^{\sigma-1/2}\)이다. 이렇게 해야 쌍대 급수 \(\sum d^{-2(1-s)}\)를 수렴 영역 밖에서 합하는 오류를 피한다.
3. 임의의 작은 \(\delta>0\)를 정하고 \(d^2n\le k^{1+\delta}\)로 자른다. 나머지는 \(A\)를 크게 택하면 \(O(k^{-100})\)이고, 그 근거는 \(|\lambda_f(a)\lambda_f(n^2)|\le\tau(a)\tau(n^2)\)와 조화 질량 상계다. 비대각 Bessel 인자는 \(x=4\pi\sqrt a\,n/c\), \(\nu=k-1\)이다. \(n\le c_a k\)인 부분은 \(c_a>0\)를 충분히 작게 고르면 팩토리얼 상계로 \(c\)합까지 지수적으로 작다. \(c>C_a k^\delta\)도 같은 상계에 \((C_a k^\delta/c)^\nu\) 꼬리를 붙이면 된다. 따라서 남는 범위는 \(n\gg_a k,\ d\ll_a k^{\delta/2},\ c\ll_a k^\delta\)다.
4. 고정된 남은 \(c\)에 대해 \(\sum_{c_a k<n\le k^{1+\delta}}|J_\nu(4\pi\sqrt a\,n/c)|\ll_a c\,k^{1/2+O(\delta)}\)이다. 실제로 \(x\le\nu/2\)는 지수적이고, \(|x-\nu|\le\nu^{1/3}\)인 격자점은 \(O_a(1+c\nu^{1/3})\)개로 각각 \(O(\nu^{-1/3})\)이다. \(\nu/2<x<2\nu\)에서 나머지는 \(|x-\nu|\asymp D\)로 나누면 각각 \(O((\nu D)^{-1/4})\)이고 개수는 \(O_a(1+cD)\)다. \(x\ge2\nu\)에서는 \(O(x^{-1/2})\)를 합한다. 이 세 추정은 큰 차수의 표준 균일 Bessel 전개에서 따른다. [NIST DLMF §10.20(i)](https://dlmf.nist.gov/10.20)
5. \(|S(a,n^2;c)|/c\le1\), \(|V_v|\ll_s1\)를 쓰면 각 비대각 합은 \(O(k^{1/2-\Re v+O(\delta)})\)이다. 두 번째에 \(X\)를 곱하고 \(\delta\)를 줄이면 (13)을 얻는다. 같은 증명은 \(\sigma=1,\ s\ne1\)에서도 작동한다. \(\sigma>1\)일 때는 (11)의 \(\mathcal P_k(a,j^2)\)가 \(j\le c_a k\)에서 지수적으로 작고 나머지 \(n\)급수는 \(\sum_{n>c_a k}n^{-\sigma+o(1)}\)로 제어된다. 이로도 \(O(k^{1-\sigma+\epsilon})\)의 수렴을 얻는다.

따라서 임계띠에서 고정 \(s\)에 대해
\[
\begin{aligned}
 E_k(s)&=\frac{\zeta(s)}{\zeta(2s)}
              O_{s,\epsilon}(k^{1/2-\sigma+\epsilon}),\\
 R_k(s;1)&=\zeta(s)\{\zeta(2s)+O_{s,\epsilon}(k^{1/2-\sigma+\epsilon})\},\\
 R_k(s;|\lambda_f(2)|^2)&=\zeta(s)\{\zeta(2s)(1+2^{-s})
                              +O_{s,\epsilon}(k^{1/2-\sigma+\epsilon})\}.
\end{aligned}\tag{14}
\]
복소수의 부호를 말하는 식이 아니다. 두 중괄호는 각각 영이 아닌 값으로 가므로 고정 \(s\)에서 충분히 큰 \(k\)에는 비영이다. 이 사실은 \(\zeta(s)=0\)이라는 가정과도 양립한다. \(\rho\)가 가정한 영점이면 **각각의 유한 \(k\)**에서 이미 \(R_k(\rho;w)=E_k(\rho)=0\)이다. 극한·접속의 순서를 바꾸거나 \(\zeta(\rho)\)로 나눌 필요가 없다.

## 3. 두 장벽의 정확한 논리

| 명제 | 판정과 이유 |
|---|---|
| 짧은 길이에서 \(\mathcal Q_k\)가 영점을 배제하는 부호를 갖는다 | 거짓. (4), (6)의 양의 커널은 제타 영점 가정 없이 얻는다. |
| \(N>\sqrt{k}\)이면 진동 때문에 장벽이 생긴다 | 작은 인자 추정의 한계는 참이다. 진동의 보편적 상쇄는 성립 근거가 없고 비대각의 양·음 사례가 모두 있다. 지정한 \(x\)에서의 엄밀한 장벽은 (7)과 (9)의 양의 하한·평균이다. |
| 모든 \(w_f\ge0\)에서 \(R_k(s;w)\ne0\)의 증명은 본질적으로 순환이다 | 논리적으로 거짓. (10)은 \(R_k\ne0\iff[\zeta(s)\ne0\ \land\ B_{k,w}(s)\ne0]\)이다. 영가중치에서는 \(R_k\)가 항등 0이다. 독립 추정으로 비소멸을 보였다면 정당한 충분조건이다. (12)–(14)로는 그 독립 추정을 제공하지 못한다. |
| 비음수 Dirichlet 계수의 Landau 정리로 임계띠의 복소 영점을 검출할 수 있다 | 거짓. 양의 질량을 갖는 \(w_f\ge0\)에서는 \({\rm Res}_{s=1}A_{k,w}=\sum_f^{\rm h}w_f L(1,\mathrm{Sym}^2 f)/\zeta(2)>0\)이고 절대수렴 가로좌표는 1이다. 정리가 강제하는 실특이점은 이 극점에서 충족된다. 부호 있는 \(E_k\) 자체에는 비음수 계수 전제를 적용할 수 없다. |

마지막 주장은 명시적인 대조로도 확인된다. 임의의 \(1/2<\beta<1\)에 대해 \(F_\beta(s)=\zeta(s)(1+2^\beta 2^{-s})\)의 계수는 \(1+2^\beta{\bf1}_{2\mid n}>0\)이다. 우측 끝 실극점은 1이면서 \(F_\beta(\beta+i\pi/\log2)=0\)이다. 이 예는 계수 양성·실극점만을 쓰는 추론을 반박한다. 실제 제타의 반례를 구성하는 예로 쓸 수 없다. 두 장벽이 배제하는 것은 지정된 통계와 함의이며, 다른 가중치·다른 독립 산술 부등식의 가능성은 열려 있다.


## 4. 저무게 계산과 독립 검산

\(s_1=1/2+14.134725141734693790\ldots i\)는 실제 첫 영점이고 \(s_m=0.75+2i\)는 일반 복소 대조점이다. \(s_m\)을 가상의 영점으로 처리하지 않았다. 고유형식은 같은 무게 안에서 \(\lambda_f(2)\) 오름차순이다. RS 열은 \(\zeta(s)L(s,\mathrm{Sym}^2 f)\)의 곱으로 생성하지 않았다.

| \(k\) | \(\lambda_f(2)\) | \(L(1/2,f)\) | \(L(s_1,\mathrm{Sym}^2 f)\) | \(\lvert L(s_1,f\times f)\rvert\) 직접 | \(L(s_m,\mathrm{Sym}^2 f)\) | \(L(s_m,f\times f)\) 직접 |
|---:|---:|---:|---:|---:|---:|---:|
| 12 | -0.530330 | 0.79212284 | 4.14578-1.32638i | 4.89e-56 | 0.83834+0.47251i | 0.59351-0.03956i |
| 16 | 1.193243 | 1.52056167 | 1.30550-0.68560i | 3.22e-54 | 1.29406-0.04751i | 0.65305-0.46278i |
| 20 | 0.629767 | 1.98173541 | 2.47917-0.30277i | 3.37e-52 | 0.82063-0.29088i | 0.32584-0.42830i |
| 24 | -1.386713 | 1.21946273 | 0.48893+0.36916i | 5.42e-50 | 1.01051-0.91553i | 0.21249-0.81560i |
| 24 | 1.759602 | 2.93320548 | 1.12844+0.85203i | 5.36e-50 | 1.32069-1.33166i | 0.23197-1.13581i |
| 28 | -1.615297 | 0.43136343 | 0.05114-0.32388i | 4.15e-48 | 0.85040-1.42260i | -0.04201-1.02358i |
| 28 | 0.900594 | 2.87274956 | -0.18533+1.17381i | 1.86e-48 | 0.35675+0.03216i | 0.19536-0.10418i |
| 32 | -0.676462 | 1.08092278 | 4.50873-0.40045i | 4.82e-47 | 0.33667+0.66472i | 0.39918+0.22971i |
| 32 | 1.538766 | 4.09058356 | 0.26213-0.02328i | 1.02e-46 | 0.48708-1.14915i | -0.13728-0.75915i |
| 36 | -0.890730 | 0.13534409 | 0.10875+0.78347i | 1.60e-45 | 0.33655-0.19690i | 0.10735-0.21578i |
| 36 | -0.144624 | 2.55805889 | -0.34077-2.45496i | 1.14e-45 | 0.25747-0.22026i | 0.05855-0.20108i |
| 36 | 1.788770 | 4.12659566 | 0.10560+0.76073i | 2.34e-45 | 0.26593-1.43728i | -0.34920-0.83325i |

### 어떻게 수치를 얻었는가

* 정수 \(q\)-전개에서 \(E_4,E_6,\Delta=(E_4^3-E_6^2)/1728\)를 생성했다. \(\Delta^jE_4^{k/4-3j}\), \(1\le j\le\lfloor k/12\rfloor\)는 서로 다른 첫 지수 \(q^j\)를 가지는 기저다. \(T_2\)의 \(q^n\) 계수 \(a(2n)+{\bf1}_{2\mid n}2^{k-1}a(n/2)\)로 정수 행렬을 만들었다. 각 계산 무게에서 단순 고유값을 얻고 \(a_f(1)=1\)로 정규화했다. \(\Delta\)의 첫 계수 \(1,-24,252,-1472\), \(\lambda_f(2)^2=1+\lambda_f(4)\), \(\lambda_f(2)\lambda_f(3)=\lambda_f(6)\)를 검사했다.
* 표준 중심값은 (1)과 \(y=1.23\)에서 분할한 비대칭 Mellin 적분을 비교했다. 대칭제곱 계수는 \(h_p=\lambda_f(p)^2-1\)일 때 \((1-h_p X+h_p X^2-X^3)^{-1}\)의 계수로 만들었다. RS 계수는 \(b(m)=\sum_{d^2\mid m}\lambda_f(m/d^2)^2\)로 따로 만들었다. 두 계산은 같은 고유형식을 입력으로 쓰며, RS 계산 중에 제타 영점값을 곱하는 단계가 없다.
* 두 Dirichlet 급수의 접속은 완성함수의 대칭으로 처리했다. 대칭제곱에는 \(g(w)=G_k(w)\), RS에는 \(g(w)=w(w-1)\Gamma_{\mathbb R}(w)G_k(w)\)를 쓴다. \(w(w-1)\)가 RS의 두 극점을 소거하고 반사에 불변이다. 각각 \(F(w)=g(w)L(w)=F(1-w)\)이므로 \(s\)에서의 \(L\)값은
\[
 \frac1{2\pi i\,g(s)}\int_{(A)}F(w)
 \left\{\frac{e^{((w-s)/b)^2}}{w-s}
       +\frac{e^{((w-1+s)/b)^2}}{w-1+s}\right\}dw .
\tag{15}
\]
첫 항의 적분선을 \(1-A\)까지 옮겨 유수를 취하고 왼쪽 적분에 \(w\mapsto1-w\)를 적용한 식이다. 대칭제곱은 \(s=1\)에서도 계산해 조화 가중치를 얻었다. 독립 대조로 \((m,n)=(1,1),(1,2),(2,3)\)에서 스펙트럼 측과 65자리 Petersson 합을 \(c=84\)까지 비교했다. 누락 절댓값은 \(2\pi(2\pi\sqrt{mn})^\nu/(\nu!(\nu-1)84^{\nu-1})\), \(\nu=k-1\) 이하이고, 높은 \(k\)에서는 수치 조화 가중치의 오차도 비교에 포함한다.
* (15)의 두 격자에서 \((n_{\max},A,\Delta t,T,b)=(1050,16,0.51,76,5.2),(1600,19,0.39,82,5.6)\)를 사용했다. 양·음 세로선 높이를 모두 합산했다. `mpmath` 작업 정밀도는 90자리이며 Dirichlet 합의 위상 회전은 247비트, 계수는 212비트 고정소수점이다. 격자를 바꾸었을 때 모든 \(L\)값의 최대 변화는 \(2.31\times10^{-34}\) 미만이다. 정밀 격자에서 \(|L_{\rm RS}-\zeta L_{\rm sym^2}|\)의 12개 형식 최댓값은 \(s_1\)에서 \(2.35\times10^{-45}\) 미만, \(s_m\)에서 \(4.35\times10^{-52}\) 미만이었다. 이는 수치 잔차이며 전체 적분 오차를 감싼 인증 구간은 아니다.

### Petersson 대각·비대각 직접 대조

아래 값은 각 \(k\)에 대해 (2)의 기하측을 계산한 것이다. \(s_m\)에서 \(\zeta(s_m)=0.51708872-0.33863253i+\cdots\)이다. 전체 표에는 \(k=12,16,20,24,28,32,36,96,192\), \(N=\lfloor k^{0.35}\rfloor,\lfloor k^{0.65}\rfloor,\lfloor k^{0.78}\rfloor\), 두 점과 두 증폭기의 조합이 들어 있다.

| \(k,N\) | 점 | 계수 | \(D_k\) | \(O_k\) | \(\mathcal Q_k\) |
|---|---|---|---:|---:|---:|
| 12, 6 | 모델 | \(\mu\) | 1.362233 | +3.701191 | 5.063423 |
| 12, 6 | 모델 | \(\Lambda\) | 0.557696 | −0.227317 | 0.330379 |
| 16, 6 | 모델 | \(\mu\) | 2.375563 | −0.334574 | 2.040989 |
| 24, 11 | 모델 | \(\mu\) | 3.406891 | +2.355890 | 5.762781 |
| 96, 19 | 첫 영점 | \(\Lambda\) | 7.708637 | −1.349917 | 6.358720 |
| 192, 60 | 첫 영점 | \(\Lambda\) | 14.530931 | +11.114032 | 25.644963 |
| 192, 60 | 모델 | \(\mu\) | 6.475960 | +1.541831 | 8.017792 |

전체 행렬 기하측은 double 정밀도의 Bessel 함수 및 유한 Fourier 변환으로 계산했다. \(r\le R,\ c\le C\) 절단을 썼고 각 \(T_k(\ell)\)의 누락 \(c\)-꼬리는
\[
 \frac{4\pi(2\pi\sqrt\ell)^\nu}{\nu!(\nu-1)C^{\nu-1}}
 \sum_{r\le R} V_k(r)r^{(\nu-1)/2}
\]
이하다. \(r\)-꼬리는 \(V_k(r+1)/V_k(r)\le e^{-2\pi}(1+1/R)^{k/2-1}\)와 Deligne 상계로 감쌌다. 두 절단 상계는 `petersson.log`에 개별 기록했다. Bessel 함수의 부동소수점 반올림은 이 상계와 별개다. 7개 저무게에서 모든 행렬 원소를 직접 스펙트럼 합과 비교한 최대 편차는 \(7.2\times10^{-14}\) 미만이다. \(\dim S_k<N\)에서 영이어야 할 최소 고유값이 수치상 약 \(-10^{-12}\)까지 내려간다. 이는 음의 고유값 인증에 사용할 수 없다. 세 가중치에 대한 \(R_k(s_m;w)\)와 \(E_k(s_m)\)도 로그에 있다.

짧은 길이는 저무게 표만으로 점근 효과를 읽기 어렵다. \(N=\lfloor k^{1/4}\rfloor,\ R=\lfloor k/6\rfloor,\ \nu=k-1,\ a=k/2\)에서 아래의 해석적 상계를 계산했다.
\[
\begin{aligned}
 \|D_k-2K_N\|&\le 2N^2 e^{a-x}(x/a)^a,\quad x=2\pi N^2<a,\\
 \|O_k\|&\le N^2\left[
 \frac{8\pi\sqrt R\,\zeta(\nu)(2\pi N\sqrt R)^\nu}{\nu!}
 +\frac{2(1+8N)2^a e^{-\pi(R+1)}}{1-e^{-\pi}}\right].
\end{aligned}
\]
첫 식은 Poisson 꼬리에 대한 Chernoff 상계다. 둘째 식에서 \(r>R\)에는 감마분포의 지수모멘트로 \(V_k(r)\le2^a e^{-\pi r}\), \(\sum_f^{\rm h}1<2,\ \tau(r)\le2\sqrt r\)를 적용했다. \(r\le R\)에는 팩토리얼 Bessel 상계를 적용했다. 행렬의 크기와 약수 개수에 대해 \(N^2\)를 한 번 곱했다. 아래는 상용로그 상계를 안전한 쪽의 정수로 올림한 값이다.

| \(k\) | \(N\) | \(\log_{10}\lVert D_k-2K_N\rVert\) 상계 | \(\log_{10}\lVert O_k\rVert\) 상계 |
|---:|---:|---:|---:|
| 4096 | 8 | −730 | −242 |
| 16384 | 11 | −5227 | −1255 |
| 65536 | 16 | −29359 | −5034 |

(8)은 소수 \(2,3,5,7,11,13\)에서 \(\mu\)의 전체 제곱자유 약수와 \(\Lambda\)의 소수별 8제곱까지의 **유한** 항등식으로도 대조했다. 직접 약수 Gram 합과 Euler 인자별 계산 차이는 \(1.4\times10^{-74}\) 이하였다. 무한곱의 증명은 §1.2의 절대수렴에서 얻는다.

### 임계띠의 독립 무게 평균

일반점 \(s_m=0.75+2i\)에서 (13)의 두 대각 주항과 직접 비교했다. §2.2의 양쪽 근사함수방정식에서 \(\sum_f^{\rm h}\lambda_f(a)\lambda_f(n^2)\)를 Petersson 합으로 생성했다. 이 계산에는 개별 고유형식의 \(L\)값이 들어가지 않는다. 표의 두 번째·세 번째 열은 각각 \(|B_{k,1}-\zeta(2s_m)|\)와 \(|B_{k,|M|^2}-\zeta(2s_m)(1+2^{-s_m})|\)이다. \(M=\lambda_f(2)\)다.

| 무게 | 비가중 평균의 오차 | 가중 평균의 오차 | 잔차의 크기 |
|---:|---:|---:|---:|
| 12 | 2.097777 | 0.802908 | 1.735526 |
| 36 | 0.681167 | 0.861334 | 0.563541 |
| 96 | 0.175240 | 0.423831 | 0.144979 |
| 192 | 0.275768 | 0.321064 | 0.228148 |
| 384 | 0.209755 | 0.212748 | 0.173534 |
| 768 | 0.094468 | 0.140466 | 0.078155 |

마지막 열은 \(|E_k(s_m)|\)이다. 오차는 개별 무게에서 단조롭지 않다. 계수 절단 \(4k,8k\), 평활 폭과 Mellin 격자 간격을 동시에 바꾼 최대 편차는 \(3.9\times10^{-10}\) 미만이다. \(k=12,36\)의 고유형식 독립 계산과의 차이는 두 가중치 모두 \(1.5\times10^{-14}\) 미만이었다. 이 표는 손증명 (13)의 지수를 추정하는 데 사용하지 않았다. 세부 매개변수와 복소 평균은 `verify_strip.py`와 `strip.log`에 있다.

### 신규성 및 재현

(4), (7)–(8), (12), (13)은 이 보고서에서 손으로 유도했다. (9)는 알려진 평균 정리의 적용이다. Kowalski–Michel의 큰 레벨에서의 해석적 랭크, Conrey–Iwaniec의 비튼 중심값 3차 모멘트와 대상·무게·모멘트 차수가 다르다. Ng (2004)는 저자·연도만으로 논문을 특정할 수 없고, 해당 저자의 발표 목록에는 Möbius 부분합과 제타 도함수 모멘트가 모두 있다. 이 결과들에 대한 개선을 주장할 근거는 없다. 남은 문제는 공통 인수의 비소멸을 전제하지 않고 (10)의 곱 전체의 절댓값을 아래에서 제어하는 산술 부등식이다. 이번 결과에서 그런 부등식은 도출되지 않았다. [Kowalski–Michel](https://www.epfl.ch/labs/tan/wp-content/uploads/2018/10/DMJ.pdf) · [Conrey–Iwaniec](https://annals.math.princeton.edu/articles/11140) · [Ng의 논문 목록](https://www.cs.uleth.ca/~nathanng/RESEARCH/research.html)

계산 환경은 Python 3.11.15, mpmath 1.4.1, SymPy 1.14.0, NumPy 2.4.6, SciPy 1.17.1이다. `values.json`은 각 고유형식의 정규화 계수와 수치 \(L\)값을 담아 독립 대조에 사용한다. 이 폴더에서 다음을 실행하면 수치 계산 네 가지를 재현할 수 있다. 기존 실행 디렉터리를 보존하려면 먼저 이 폴더를 복사한 뒤 복사본에서 실행한다.

```sh
PY=python3
"$PY" -B verify_forms.py
OPENBLAS_NUM_THREADS=1 "$PY" -B verify_petersson.py
"$PY" -B verify_amplifiers.py
OPENBLAS_NUM_THREADS=1 "$PY" -B verify_strip.py
shasum -a 256 -c SOURCE.sha256
```

해시에는 보고서·스크립트·수치 데이터·실행 로그를 포함한다. `verify_paths.py`는 별도의 고정 Git 트리 파일명 대조이며 로컬 이웃 캐시 또는 네트워크가 필요하다. 수치 검증 네 가지는 네트워크에 의존하지 않는다.

