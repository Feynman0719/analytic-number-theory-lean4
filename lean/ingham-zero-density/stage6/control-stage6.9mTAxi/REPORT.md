# Ingham 대조 과제 ⑥ · 균등 영점 밀도 상계

[완성된 목표](TargetDraft.lean)는 모든 실수 \(1/2\le\sigma\le1,\ T\ge2\)와 모든 유한 영점 부분집합에 대해 한 상수 \(C>0\)로 Ingham의 \(\log^5 T\) 상계를 준다. 그 전 단계에서 같은 전 범위에 대한 \(\log^3 T\) 상계를 증명했다. \(N(\sigma,T)\)는 \(\Re\rho=\sigma\)와 \(\Im\rho=T\)를 포함하고 \(0<\Im\rho\)인 제타 영점을 해석적 중복도로 센다. 미형식화 문헌 입력은 0개다.

## 세 줄 요약

- 신규 파일은 [Mass.lean](Mass.lean), [Powers.lean](Powers.lean), [Interior.lean](Interior.lean), [JensenCount.lean](JensenCount.lean), [TotalCount.lean](TotalCount.lean), [Closure.lean](Closure.lean), [TargetDraft.lean](TargetDraft.lean), [Signature.lean](Signature.lean)과 검증 기록이다.
- 범위는 \(T\ge8,\ \sigma\ge1/2+2/\log T\)의 내부 상계, \(T\ge2\)의 임계선 총계, \(2\le T<8\)의 균등 상계 및 \(T\ge2,\ 1/2\le\sigma\le1\)의 최종 정리다.
- 재현 명령은 LeanProve 루트에서 `sh .runs/control-stage6.9mTAxi/replay.sh`다. 새 로컬 폴더에서 신규 모듈만 엄격 빌드한 후 증명 객체를 내보내고 nanoda를 실행한다.

## 내부 구간

\(q(\sigma)=3(1-\sigma)/(2-\sigma)\), \(\ell=\log T\)라 하자. \(K=\lceil T\rceil,\ X=K-1,\ \delta=1,\ a=\sigma-1/\ell\)을 ⑤의 `Stage6Check.rectangle_count`에 대입했다. \(T\le K<T+1,\ \log K\ge\log 8>2\)이므로 오른쪽 보간선은 \(1+1/\log K\le3/2\)이다. 직사각형 조건과 \(0<e<\min(1,1/\ell)\)가 동시에 성립하는 이동을 골랐다. \(\sigma\ge 1/2+2/\ell\)이면 \(x=a-e\ge1/2\)이고, 왼쪽 계수식의 간격은 \(\sigma-x\ge1/\ell\)이다.

왼쪽·오른쪽 모멘트 예산은 각각 \(DT\ell^2,D\ell^2\) 이하이다. \(\beta=1+1/\log K\)일 때 왼쪽 예산의 보간 지수 \(u\)는
\[
u=\frac{3(\beta-x)}{3\beta-1-x}
\le q(\sigma)+\frac9\ell,\qquad
T^u\le\exp(9)\,T^{q(\sigma)}.
\]
이 부등식은 \(\sigma\le1\)에서 사용한다. 두 예산의 지수 합은 1이므로 모멘트에서 \(\ell^2\)가 남고, \(\sigma-x\)로 나눌 때 \(\ell\) 한 개가 더 생긴다. 경계 오차 \(O(\ell)\)까지 포함한 결과가 `interior`다. \(\sigma>1\)에서 영점집합이 빈 것까지 합친 형태는 `interior_all_sigma`이다. [내부 증명](Interior.lean) · [지수와 경계 오차](Powers.lean) · [범위 합성](Closure.lean)

## 임계선과 작은 높이

정칙화한 함수 \(\zeta_1(s)=(s-1)\zeta(s)\)의 중심을 \(c_n=2+i(n+1/2)\)로 두었다. \(1/2\le\Re s\le1,\ n\le\Im s<n+1\)인 점은 \(c_n\)에서 거리 \(13/8\) 이내에 있다. 바깥 반지름 \(7/4\)의 원에서는 \(\Re s\ge1/4\)이므로 ②에서 이미 검증한 Mellin 공식 기반 성장 상계가 적용된다. \(n\le T\)이면 \(|\zeta_1(s)|\le100T^2\)이고 중심에서는 \(|\zeta_1(c_n)|\ge1/4\)이다. Jensen 부등식은 안쪽 원판의 중복도 합을 \(\log(400T^2)/\log(14/13)\)로 제한한다. \(s\ne1\)에서 정칙화 전후의 영점 차수가 같다는 점도 Lean으로 증명했다.

각 영점을 \(n=\lfloor\Im\rho\rfloor\)인 한 구간에 배정해 원판의 겹침을 처리했다. \(0\le n\le\lfloor T\rfloor\)로 합하면 \(N(1/2,T)\ll T\log T\)이고, \(2\le T<8\)에서는 절대상수 상계가 따른다. \(\sigma<1/2+2/\ell,\ \sigma\le1\)이면 \((1-q(\sigma))\ell\le4\)이므로 \(T\le\exp(4)T^{q(\sigma)}\)이다. 이 비교로 내부 구간과 연결했다. 마지막에는 \(\log T\ge\log2>0\)을 써서 \(\log^3 T\le(\log2)^{-2}\log^5 T\)를 적용했다. [Jensen 원판](JensenCount.lean) · [높이 구간별 합](TotalCount.lean) · [끝점과 작은 높이](Closure.lean)

## 공리·시그니처·독립 검증

①–⑤의 소스와 컴파일 캐시는 읽기 전용 입력으로 사용했다. 이전 배포 ZIP에 들어간 Lean 소스 65개의 바이트가 현재 파일과 모두 일치한다. 신규 코드에서 이전 연구 모듈에 대한 직접 import는 `Stage6Check` 하나다. 내부 구간에는 그 모듈의 `rectangle_count`를 사용했고, Jensen 증명은 이미 그 의존성에 포함된 ②의 `quarter_growth`와 `right_zeta_lower`를 재사용했다. [기존 소스 대조](prior-source-check.log)

원본 초안과 새 정리의 선언 헤더를 바이트 단위로 대조했다. 원본과 같은 수식을 별도로 정교화하고 Lean의 타입 표현식도 구조적으로 대조했다. 추가로 원래 Mathlib 문맥의 초안과 새 증명을 각각 읽는 별도 Lean 프로세스의 타입 직렬화가 일치했다. 양화사는 \(\exists C>0,\ \forall\sigma,T,\ \forall S\) 순서이며 지수는 실수이다. 빈집합뿐 아니라 구간 내의 임의의 유한 영점 부분집합에 적용되는 상계이고, ①의 동치로 전체 중복도 계수 상계와 연결된다. [헤더 해시](signature-text.log) · [구조 비교](Signature.lean) · [분리 실행 지문](semantic/original-elaboration.log)

신규 선언은 정리 19개와 정의 2개로 총 21개다. 이 중 정리 1개는 시그니처 대조용이다. 환경은 macOS arm64, Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`이다. x86-64 Linux 재빌드는 미검증이다. 구성된 Lima 게스트는 Apple Silicon의 VZ를 사용하고, 게스트의 Rosetta 실행과 binfmt는 모두 꺼져 있다. 로컬에서 x86 Linux를 구동할 QEMU·컨테이너 런타임도 확인되지 않았다. [플랫폼 확인](platform-check.log)

## 플랜 A의 기록 정정

`planA-centered-tail`의 상태는 **MRSTT 식 (1.6)의 \(\mu\)판 최대형 상계를 가정한 조건부 손증명**이다. 원문 식 (1.6)은 \(\Lambda-\Lambda^\sharp\)에 쓰였고 저자들은 \(\mu\)에 대해서도 유사한 증명이 성립한다고 설명한다. 이 입력은 ⑥의 증명 의존성에 들어가지 않는다. 프로젝트 README의 해당 결과 문장에 조건을 명시했다. [원문 §1.1](https://arxiv.org/html/2411.05770v2#S1.SS1) · [당시 가정 감사](../checkpoint-audit.8hphOq/AUDIT.md)

## 기준 8

| 질문 | 판정 | 근거 |
|---|---|---|
| 알려진 비자명 정리를 독립적으로 재증명했는가? | 예 | 고정 Mathlib와 ①–⑤의 검증된 증명에서 Ingham의 밀도 상계를 도출했다. 사용한 고전적 추정법과 현대 문헌의 보간 구조는 보고서에 명시했다. |
| 알려진 최선 지수·상수·범위를 개선했는가? | 아니오 | \(\log^3 T\)형 비교 결과가 이미 있다. 이 실행은 절대상수 존재를 증명한다. |
| 남은 미해결 명제가 RH·qRH급보다 약해졌는가? | 아니오 | 대조 과제 ⑥은 종료되었고 RH 경로에 대한 진전은 없다. |

비교 문헌은 [Ingham 1940](https://doi.org/10.1093/qmath/os-11.1.201)과 [Chourasiya–Simonič, 정리 1 및 따름정리 1](https://arxiv.org/html/2507.15184v1#S2.SS1)이다.


## 종료 측정

신규 8개 모듈과 공리 출력용 모듈을 경고 오류 모드로 컴파일했다. 검증 스크립트 종료 코드 0. 이름 있는 새 선언 21개가 각각 세 표준 공리만 사용하고, 모두 엄격 모드 nanoda가 검사한 내보내기에 들어 있음을 대조했다. nanoda가 의존성을 포함해 66,949개 선언을 오류 없이 검사했다. 이 환경에서 증명 내보내기 실행 파일의 이름은 `leanexport`다. 대조 과제의 남은 보조정리는 0개다. 작업 중 해결한 장애는 Lean 기술 문제였으며, Jensen 약수의 정수·자연수 소멸차수 변환과 유한합 분할이 해당한다. 작업 시간은 15:06:53–15:19:14 KST, 12분 21초다. [공리](axioms.log) · [커널 영수증](kernel.log) · [내보내기 대조](receipt-check.log)
