# MR2016 2단계 · 평활 폰 망골트 합과 두 응용

**[신규 파일]** 핵심 증명은 [Mellin.lean](Mellin.lean), 두 응용은 [MRApplications.lean](MRApplications.lean)과 [DistanceLink.lean](DistanceLink.lean)에 있다. [빌드 순서](modules.txt) · [검증 루트](roots.txt) · [타입 및 공리](Audit.log) · [nanoda 결과](kernel.log)  
**[범위]** 고정 로그 가우스 가중치의 균등 Mellin 이동, §3의 두 날카로운 소수 조화합과 실수 계수 거리 하계, §8.3의 매개변수에서 소수 지지 Halász 제곱합을 증명했다. 13개 루트에 대해 nanoda가 전이 의존 선언 **67,893개**를 통과했다.  
**[재현 명령]** 프로젝트 루트에서 `sh .runs/mr2016-stage2.9SlUDb/verify.sh`를 실행한다. 새 로컬 실행 폴더를 만들고 17개 Lean 파일을 경고 오류 모드로 빌드한 뒤 같은 루트를 export하여 nanoda로 검사한다.

## 평활합에서 실제로 증명한 부등식

\(B=e^b\), \(b\ge0\), \(U\ge1\), \(|u|\le U/2\)로 둔다. 실수 로그 변수에서 가우스 가중치를 택했다. 그 선택으로 역변환은 복소 가우스 적분이 되고, \(\log p\in[b,b+1]\)인 소수에는 가중치가 \(e^{-1/4}\) 이상이다. \(s=1\)의 극점은 명시적으로 유지한다. 다음 표기에서 \(g=\pi^{1/2}\), \(m_2=\sum_{n\ge1}\Lambda(n)/n^2\)이다.

\[
\begin{split}
 S_b(u)&=\sum_{n\ge1}\Lambda(n)n^{iu}\exp\bigl(-(\log n-b)^2/4\bigr),\\
 K_{b,u}(s)&=\exp((s+iu)^2+b(s+iu)),\\
 D&=(1+\log(U+4))^{3/4}(1+\log(1+\log(U+4)))^3,\qquad d=a/D,\\
 M&=d^{-1}+C(1+\log(U+2))D.
\end{split}
\]

절대상수 \(0<a\le1/8,\ C>0\)가 존재하여 위 범위 전체에서

\[
\begin{aligned}
|g S_b(u)-2\pi K_{b,u}(1)|\le {}&
 e^{(1-d)^2+b(1-d)}M\sqrt{\pi}\\
 &+2 e^{4+2b-U^2/4}M(1+d)\\
 &+e^{4+2b-U^2/8}m_2\sqrt{2\pi}.
\end{aligned}
\]

세 줄은 각각 이동 후 수직선, 위·아래 수평변, 원래 수직선 \(\Re s=2\)에서 빠진 꼬리의 상계다. \(g\)의 Lean 표현은 복소 거듭제곱이다. \(n=0\)을 포함하는 Lean 무한합에서 그 항은 \(\Lambda(0)=0\)으로 사라진다. [역변환 및 절대수렴](Gaussian.lean) · [등고선 항등식](MRContour.lean) · [균등 부등식](Mellin.lean)

| 증명 단계 | 구현과 적용 조건 |
|---|---|
| 영점과의 거리 | 높은 영점에는 Track A의 `Salt.Vk.zeta_zero_free_region_pow`를, 낮은 영점에는 `ShortPrimes.ClassicalRegion.zeta_zero_free_region`을 사용한다. \(|\Im s|\le U\)에서 \(|s-\rho|<d\)이면 \(|\Im\rho|\le U+1\)이므로 수평 영점 간격 \(2d\)와 모순된다. 이 유클리드 거리를 `ShortPrimes.disc_log_bound`에 넣어 \((s-1)\zeta(s)\)의 정칙 연장의 로그미분을 제어한다. [Strip.lean](Strip.lean) |
| 극점과 역변환 | 직사각형 전체에서 정칙화한 ζ가 사라지지 않음을 먼저 증명한다. \(K(-\zeta'/\zeta)\)의 경계 적분은 \(2\pi iK(1)\)이다. 오른쪽의 디리클레 급수에서 합과 적분을 교환할 때 각 항의 적분가능성과 적분 노름의 합가능성을 모두 증명한다. [MRContour.lean](MRContour.lean) · [Gaussian.lean](Gaussian.lean) |
| 날카로운 구간 | 평활합에 \(e^{-s}\)를 곱해 로그 척도 \(s\)에 대해 적분한다. 양 끝점이 \(w\)만큼 움직일 때 유한 절단에 균등한 오차 \(2(\log 4+4)e^{\lvert w\rvert}\)를 Mathlib의 Chebyshev 상계로 얻는다. 이 오차를 가우스에 적분한 뒤 절단을 무한대로 보낸다. \(\lvert u\rvert\ge1\)이면 정규화한 극점은 상수 배의 \(e^{ius}\)여서 임의의 적분 길이에 대해 균등하다. [Endpoints.lean](Endpoints.lean) · [Transfer.lean](Transfer.lean) · [SharpBlock.lean](SharpBlock.lean) · [SharpEstimate.lean](SharpEstimate.lean) |
| 소수 추출 | Mathlib의 `ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div`를 법 1에 적용한다. 합가능한 비소수 항을 제거하고 \(1/\log p\)를 구간 지시함수의 적분으로 표현해 부분합 추정을 옮긴다. [Harmonic.lean](Harmonic.lean) |
| 소수 지지 제곱합 | 양의 가중치로 소수 블록을 모든 폰 망골트 항으로 확대한다. 쌍대 제곱을 전개하면 Gram 행렬 성분은 \(S_b(t-v)\)이다. 서로 다른 시점이 1 이상 떨어져 있으면 가우스의 행합은 \(e\sqrt{2\pi}\) 이하이다. 행합 부등식과 유한 Cauchy–Schwarz로 임의 복소계수에 대한 원래 방향을 얻는다. [Gram.lean](Gram.lean) · [Applications.lean](Applications.lean) · [Primal.lean](Primal.lean) |

## 원문과 적용 범위의 대조

**§3.** \(L=\log X,\ \log y=L^{49/64}\)로 둔다. 절대상수 \(K>0\)가 존재하며, 각 고정 \(A\ge0\)와 충분히 큰 실수 \(X\)에서 \(1\le|\alpha|\le X^A\)이면 두 식이 동시에 성립한다.

\[
\left|\sum_{y<p\le X}\frac{\cos(k\alpha\log p)}p\right|\le\frac K{\log y},
\qquad k=2,4.
\]

`primes_mem`은 구간의 열린 왼쪽 끝과 닫힌 오른쪽 끝, 소수 조건을 증명한다. \(K\)는 \(A\) 앞에서 양화하며, 충분히 큰 \(X\)의 문턱은 \(A\)에 의존할 수 있다. 1단계에서 인증한 실수 계수 부등식에 이 두 상계를 대입한 결과도 같은 export에 들어 있다. 소수 블록 \(P=(y,X]\cap\mathbb P\)에서 \(|f(p)|\le1\)이면

\[
\sum_{p\in P}\frac{1-f(p)\cos(\alpha\log p)}p
\ \ge\ \frac{19}{64}\sum_{p\in P}\frac1p-\frac{21K}{64\log y}.
\]

원문의 Lemma 2는 더 넓은 영점 부재 영역에서 다른 절단과 거리 상수를 사용한다. 이 실행은 1단계에서 정한 두 조화항 경로를 구현했다. 위 거리 하계에서 보통의 소수 역수합은 그대로 남아 있다. [원문 §3, pp. 1025–1026](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=11) · [두 조화합](MRApplications.lean) · [거리 하계](DistanceLink.lean)

**§8.3.** \(L^{47/48}-1\le b\le L,\ B=e^b\)이고 \(P\)는 \(b\le\log p\le b+1\)인 소수의 임의 유한 부분집합이다. \(\mathcal T\subset[-X^A,X^A]\)는 1-분리된 유한 집합이고 \(|\mathcal T|\le e^{L^{1/8}}\)이라 하자. 절대상수 \(K>0\)로 각 고정 \(A\ge0\), 충분히 큰 \(X\), 임의 복소계수 \(z_p\)에 대해

\[
\sum_{t\in\mathcal T}\left|\sum_{p\in P}z_p\,p^{-it}\right|^2
\le K\,\frac{B}{\log B}\sum_{p\in P}|z_p|^2.
\]

원문의 \(b=v/H\)에서 바닥함수로 줄어드는 부분은 왼쪽 끝의 \(-1\)에 포함된다. \(P\subset[B,2B]\)인 dyadic 블록과 \(H\ge1\)인 길이 \(1/H\)의 로그 블록을 모두 허용한다. §8의 증명은 평균값 정리로 \(T\le X\)에 환원하며, §8.3은 Lemma 8에서 \(|\mathcal T_L|\ll\exp(L^{1/48+o(1)})\)을 얻어 Lemma 11을 적용한다. 이 집합 크기는 충분히 큰 \(X\)에서 검증한 \(e^{L^{1/8}}\) 범위에 든다. 구성한 집합 \(\mathcal T_L\) 자체의 크기를 증명하는 Lemma 8은 별도 노드다. [원문 Lemma 11](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=17) · [§8의 높이 환원](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=23) · [§8.3 적용](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=28) · [최종 Lean 타입](Audit.log)

**지수 여유.** \(U=\exp((A+16)L)-4\)를 택한다. \(D(U)\le L^{97/128}\)가 충분히 큰 \(L\)에서 성립한다. §3에서는 \(49/64-97/128=1/128>0\)이므로 다항로그 손실을 흡수한다. §8.3에서는 바닥 오차까지 덮도록 \(b\ge L^{31/32}\)를 사용한다. \(31/32-97/128=27/128>1/8\)이므로 비대각 오차에 집합 크기를 곱해도 허용 범위에 든다. 지수 비교부터 최종 균등 부등식까지 Lean이 검사했다. [Scales.lean](Scales.lean) · [MRApplications.lean](MRApplications.lean)

## 검증과 본정리의 남은 범위

- Lean 4.36.0 `611c117b`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`를 사용했다. 기존 control-storage 해시 목록 178개가 모두 일치했다. 1단계의 [Distance.lean](../mr2016-stage1.okFdnk/Distance.lean)을 이 실행의 [MRMinorant.lean](MRMinorant.lean)으로 동일하게 복사했다. [환경](lean-version.txt) · [캐시 대조](control-hash.log)
- 13개 루트 각각의 `#print axioms` 출력은 `[propext, Classical.choice, Quot.sound]`이다. nanoda 설정은 허용 목록 밖 공리에 오류를 낸다. 명시적 매개변수 조건 외에 미증명 해석 정리를 인자로 받는 최종 선언은 없다. [루트 목록](roots.txt) · [실제 출력](Audit.log) · [설정](kernel.json) · [검사 결과](kernel.log)
- Theorem 1 본정리는 1단계의 [TargetDraft.lean](../mr2016-stage1.okFdnk/TargetDraft.lean)에 증명 자리 한 곳이 남아 있다. 이 실행의 증명 모듈은 그 초안을 import하지 않는다. 원문 §3의 일반 곱셈함수 Halász 평균값 정리, 큰 값 집합의 크기, 블록 분해와 제곱평균을 결합하는 Proposition 1 및 §9의 예외집합 정리는 남아 있다. [단계별 계획](../mr2016-stage1.okFdnk/PLAN.md)


빈 폴더에서 17개 파일을 다시 컴파일했다. 최초 실행과 재현 실행의 13개 공리 출력, nanoda 로그, 531,455,488바이트 export가 바이트 단위로 일치했다. [재현 실행 기록](replay.log) · [재현 커널 출력](../mr2016-stage2-replay.lY9Zk1/kernel.log) · [SHA-256 목록](SOURCE.sha256)
