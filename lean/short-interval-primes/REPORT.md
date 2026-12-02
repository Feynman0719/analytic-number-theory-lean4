# Track A · Ingham 짧은 구간 소수정리

**신규 파일**　최종 정리는 `TargetDraft.lean`에 있다. `WeylDensity.lean`, `VkGrowthPow.lean`, `HighZeros.lean`, `TrackARegion.lean`이 주요 중간 결론을 담는다. 전체 목록은 `modules.txt`와 `declarations.tsv`에 있다.  
**범위**　고정 실수 `5/8 < θ` 전부에 대한 ψ 점근식 및 모든 `ε>0`에 대한 소수 간격 상계. 고정 환경은 Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842다. 미형식화 문헌 입력은 0개다.  
**재현 명령**　LeanProve 루트에서 `sh .runs/control-short-primes.lo8Ilg/replay.sh`를 실행하면 새 형제 폴더에서 소스·의존 파일 해시 비교, 신규 모듈 빌드, 전체 공개 선언의 공리 검사, lean4export와 nanoda 검사를 수행한다.

**기준 8**　① 알려진 비자명 정리의 독립 재증명 **아니오**. Ingham의 논증, 봉인본, 아래에 기록한 SALT 증명을 재사용했다. ② 알려진 최선 지수·상수·범위 개선 **아니오**. ③ RH·qRH급 미해결 명제 약화 **아니오**. 이 세 판정은 RH 연구의 척도다. 대조 과제의 판정은 아래의 사전 고정 검증 기준을 따른다.

## 목표와 증명

`control_ingham_short_primes`의 첫 번째 절은 모든 실수 θ>5/8에 대해 실수 x가 양의 무한대로 갈 때 [ψ(x+x^θ)−ψ(x)]/x^θ가 1로 수렴한다는 명제다. 두 번째 절은 ε>0을 고른 후 C>0을 고를 수 있으며, 충분히 큰 자연수 n 전부에 대해 p(n+1)−p(n)≤C p(n)^(5/8+ε)라는 명제다. ψ는 Mathlib의 `Chebyshev.psi`로 정의되고, p(0)=2인 `Nat.nth Nat.Prime`을 쓴다. 자연수 소수의 차를 실수에서 취한다.

1. 이전 회차의 공통 높이 절단 명시공식과 영점 계수를 재사용했다. 5/8<θ<1에서는 실수부 7/8 이하의 영점이 만드는 정규화된 오차가 0으로 수렴하고, 나머지 영점합의 소멸은 두 결론을 얻기에 충분하다. θ≥1은 이전에 검증한 긴 구간의 소수정리가 처리한다.
2. `WeylCritical.lean`의 `ShortPrimes.weyl_log_bound`는 t≥2에서 |ζ(1/2+it)|≤400000 t^(1/6)(1+log t)를 준다. Euler–Maclaurin 공식의 절단 길이 N을 t²/2≤N≤t²인 이진 블록의 끝점으로 택했다. 길이 매개변수 M≤t^(2/3)에서는 3차 차분, t^(2/3)<M<t에서는 2차 차분, M≥t에서는 Kusmin–Landau 추정을 사용했다. Abel 부분합산으로 각 블록에 n^(−1/2)의 가중치를 넣었다. 켤레 대칭과 유계 구간의 연속성으로 모든 실수 높이를 덮고, 로그 하나를 임의의 양의 거듭제곱에 흡수했다.
3. `ShortPrimes.density_from_critical_growth`는 임계선 점별 지수 c를 밀도 지수 (2+4c)(1−σ)로 바꾼다. 제타 함수와 뫼비우스 다항식의 곱에 대한 임계선 제곱평균을 구하고, 오른쪽 선의 제곱평균과 같은 지수 2로 보간했다. Littlewood 직사각형에서 K=⌈T⌉, a=σ−1/log T로 취했다. 임계선 부근과 작은 T에는 전체 영점 개수 상계를 썼다. 2번의 무조건부 Weyl 상계를 대입한 `ShortPrimes.weyl_zero_density`의 결론은 모든 η>0에서
   $$N(\sigma,T)\le C_\eta T^{(8/3+\eta)(1-\sigma)}(\log T)^3,\qquad 1/2\le\sigma\le1,\quad T\ge2.$$
   Cη는 σ,T에 균등하다. Ingham 정리 3과 대조한 항목은 임계선 점별 성장에서 밀도를 얻는 함의와 지수 2+4c다. 원문 정리 5의 지수는 봉인본에 해당한다. [Ingham (1937), §§3–5](https://www.dustri.org/b/files/On_the_difference_between_consecutive_primes_-_A.E.Ingham.pdf)
4. `Salt.Vk.zeta_zero_free_region_pow`를 선택 이식해 재증명했다. 충분히 큰 |γ|에서 모든 영점에 대해
   $$1-\Re\rho\ \ge\ \frac{c}{(\log|\gamma|)^{3/4}(\log\log|\gamma|)^3}.$$
   유한 지수합의 평균값, 위상 다항식의 블록 상계, ζ의 띠 안 성장, 오일러곱의 3–4–1 부등식 및 국소 로그미분 상계를 거친다. 작은 높이는 이미 검증한 고전 영점 부재 영역과 결합했다. `zero_envelope`는 고정 A>0마다 충분히 큰 x와 모든 |γ|≤x에 대해 1−Re ρ≥A log log x/log x임을 준다. [이식한 강화 영역의 소스](https://github.com/jyh/salt/blob/9a14110f9fdfc7427f93284203aca1582b00e12a/Salt/Vk/GrowthPow.lean)
5. `high_mass_tendsto`는 q<3/8, 2≤U≤x^q에서 높은 실수부 영점의 질량을 추정한다(0<q). η를 k=1−(8/3+η)q>0이 되게 고른다. 중복도를 보존한 부분합산은 실수부 상단 b 아래에서 O((1+log x)^4/x^{k(1-b)})를 준다. 4번에 A=8/k를 대입하면 분모는 (log x)^8이다. 음의 높이는 켤레 영점의 중복도 일치를 사용하며 실수축은 고정 높이의 유한합으로 처리한다. 1−θ<a<q<3/8을 만족하는 절단 높이를 고를 수 있는 조건이 정확히 θ>5/8이다. `TrackARegion.lean`은 이 추정에 4번의 증명을 적용한다. 소수 간격으로의 이행은 기존 `gap_from_short_intervals`의 소수 거듭제곱 오차 추정을 재사용한다.

## 출처와 의존성

새 증명 모듈 60개에 공개 정리·보조정리 412개, 공개 정의·약칭 69개가 있다. 공개 선언 481개는 이식한 선언을 포함한다. 그중 462개는 SALT의 소스를 활용한 47개 모듈에서 나왔고, 나머지 19개는 이번 증명의 다른 13개 모듈에서 나왔다. 공개 목록은 Lean이 읽은 모듈별 환경에서 추출했다. 별도의 비공개 정리·보조정리 10개가 소스에 있으며, 쓰인 증명은 상위 선언의 의존성으로 검사된다.

SALT 커밋은 `9a14110f9fdfc7427f93284203aca1582b00e12a`다. `upstream-sources.tsv`에는 모듈별 원본 경로와 SHA-256을, `imports.tsv`에는 실제 import를 기록했다. 원 코드를 사용하는 모듈의 저작권 고지와 `SALT-LICENSE`를 보존했다. 강화 영역의 원래 import 폐쇄를 파일 단위로 추적하면 218개 모듈, 87,794줄이다. 이번 빌드는 필요한 증명만 새 로컬 모듈로 구성했다. 예를 들어 `VmvtPrimeCount`는 이항계수에서 얻은 `primes_in_Ioc_eff`로부터 필요한 정성적 하계를 직접 증명해 Chen 모듈들의 import를 제거한다. `VkLandau`는 이전 `Disc`의 원판 로그미분 추정에 반지름을 바꾸는 논증을 적용한다. 원 저장소 전체에 대한 인증은 이 검증의 범위 밖이다.

기존 작업에서 직접 가져온 모듈은 `Closure`, `Stage6Check`, `TargetReduction`, `ClassicalRegion`, `Disc`, `EulerPositive`, `PoleEstimate`, `RetainedZero`다. 소스와 캐시의 해시는 `basis.sha256`에 있다. 원래 목표 초안은 보존하고 이번 실행의 같은 이름 파일에서 증명을 완성했다. 명제 본문의 SHA-256은 `84eb07fa3f74ede67d7003395ea89472a0ee5fbd6212fafc270c403cdf166ca6`이다. `statement-types.log`는 실제 양화사와 타입을, `statement-audit.jsonl`은 자연어 대조의 근거를 담는다.

## 검증 결과

**Track A 판정은 성공이다.** 새 증명 모듈 60개가 각각 `-DwarningAsError=true`로 컴파일됐다. 목표 정리의 `#print axioms`는 `propext`, `Classical.choice`, `Quot.sound`만 출력했다. 공개 선언 전체 481개를 개별 검사했다. 468개는 세 공리를 모두 사용하고 6개는 propext와 Quot.sound, 2개는 propext만 사용하며 5개는 공리를 사용하지 않는다.

lean4export 3.1.0에 이 481개를 지정하여 얻은 내보내기를 nanoda_bin으로 검사했다. 허용 목록 밖 공리는 하드 오류로 설정했다. 80,749개 선언이 무오류로 통과했다. `proofs.ndjson.gz`의 압축 해제 후 SHA-256은 `63ceca61e7978efac9967206007053127f33d81f00bfba387d598a61e3ce7c9b`이다.

새 폴더 `../control-short-primes.replay.FZROSS`에 신규 모듈의 소스만 복사해 빈 신규 캐시에서 재빌드했다. 동일한 arm64 macOS에서 Mathlib 및 이전 회차의 검증 캐시를 재사용했다. 두 실행의 신규 `.olean` 60개, 공리 출력, 명제 타입 출력, 원본 내보내기의 SHA-256이 일치했다. 두 번째 nanoda 검사도 80,749개를 무오류로 통과했다. 기존 초안과 최종 명제의 본문은 문자 단위로 일치했고, 실수 거듭제곱과 자연수 인덱스를 포함하여 출력된 타입과 자연어 목표를 대조했다. 자연어 대조는 에이전트의 judgment로 기록했다.

경과 시간은 2026-11-29 **17:10:43–17:33:39 KST**, 새 실행 폴더 생성부터 재빌드·두 번째 커널 검사 종료까지 **22분 56초**다. 남은 하위 보조정리와 미형식화 문헌 입력은 각각 **0개**다. 작업 중의 장애는 **Lean 기술 문제**였다. 대표적으로 잔여류 제곱평균의 점별 부등식을 적분 추정과 별도 선언으로 나누고 적분 피적분함수의 타입을 지정해 정제 시간 초과를 해결했다. 명제 출력기에 사용한 미지원 옵션 `pp.width`도 제거했다. 그 옵션에서 종료된 진단용 재빌드 `control-short-primes.replay.SfpwKK`는 성공 횟수에 포함하지 않았다.

검증 기록은 `receipt.json`, `axioms.log`, `kernel.json`, `kernel.log`, `replay-final.log`, `export.sha256`, `proofs.ndjson.gz`에 있다.
