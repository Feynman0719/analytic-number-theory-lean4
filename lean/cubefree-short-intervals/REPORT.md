# 세제곱자유 정수의 최적 단구간 정리

## 명제

OptimalCubefree.lean 끝의 Cubefree.cubefree_short_interval_iff는 실수 C에 대해 다음 두 조건이 동치임을 진술한다.

- 모든 실수 x ≥ 2에 대해 x < n ≤ x + C x^(1/7) log x이고, 모든 자연수 소수 p에 대해 p³ ∤ n인 자연수 n이 존재한다.
- 1/(2^(1/7) log 2) ≤ C이다.

필요성은 x=2에서 첫 후보가 3이라는 사실에서 따른다. 충분성에는 등호인 상수도 들어간다.

## 중간 구간의 인증 방법

Y=x^(1/7), h=pY, M=zY로 치환한다. 여기서 p는 구간 길이를 정하는 양의 정수이다. 소수 인수는 별도의 변수로 센다. 이 치환에서 네 점 간격 부등식의 두 계수 중 하나는 Y의 일차식, 나머지 계수의 세제곱 상계는 350 p³ z¹¹이다. 수치 계산에 exp의 근삿값이 필요하지 않다.

edge(i)=(4+i mod 4) 2^(⌊i/4⌋−2)로 두고, 셀 양 끝의 일곱제곱근을 자연수 L과 U로 감싼다. 계산한 후보 p, L, U에 대해 2p⁷ ≤ ⌊i/4⌋⁷, L⁷ ≤ edge(i), edge(j) ≤ U⁷를 검사한다. 이 조건들이 셀 전체에서 pY가 허용 길이 이하임을 보장한다.

큰 소수의 범위는 z에서 z+⌊z/25⌋로 이동하며 덮는다. 두 점·세 점 간격 상계 및 처음 r개의 짝수 간격을 제외한 네 점 상계에서 각각 삭제 개수의 상계를 구해 가장 작은 값을 쓴다. 제곱근 등의 후보는 정수 뉴턴 반복으로 구하고, 채택하기 전에 거듭제곱 부등식을 검사한다. 개수를 Y/10⁶ 단위로 올림해 더한다. 마지막 z에서 구간 오른쪽 끝점이 (zL)³ 이하임을 검사한다. 셀의 정수 부등식은 Lean의 decide로 검사한다. ChunkCell은 Lean 내부에서 폭과 컷오프 후보를 골라 최대 48개 소수 구간씩 증명항을 만든다. 커널은 선택한 후보의 실제 비용과 다음 시작점을 다시 계산하고, Hints.consume이 검증된 비용만 연결한다. 외부 계산표를 읽지 않는다.

시작 인덱스 764와 마지막 인덱스 3752의 끝점은 정확히 2^191과 2^938이다. 공개 Segment 정리의 양 끝점은 닫혀 있다. 938 log 2 > 650이므로 종전의 log x ≥ 650 반직선 정리와 겹친다.

## 파일과 재현

- ScaledShell.lean, FourScore.lean, BaseCert.lean, TrialCert.lean에서 정수 예산이 실제 소수 세제곱 배수의 개수에 주는 상계를 증명한다.
- CompactSieve.lean, GridGlue.lean, CellGlue.lean, GlueRange.lean에서 체·격자·실수 셀·끝점을 연결한다.
- NatBounds.lean과 Cells.lean은 정수 인증을 정의한다. Cert로 시작하는 각 모듈은 해당 인덱스 범위의 인증을 계산한다.
- OptimalCubefree.lean에서 양 끝의 기존 모듈과 중간 구간을 결합한다. 부모의 geometric, compact, continuation 및 verify_cubefree 캐시를 사용한다.

설치된 디렉터리에서 `python3 verify.py`로 소스에서 다시 빌드한다. `shasum -a 256 --quiet -c RECEIPT.sha256`로 저장된 소스와 산출물을 대조한다. 최종 검사 기록은 axioms.log와 nanoda.log에 있다. 본 묶음의 정량적 범위는 최적 상수의 전 구간 정리이다.
