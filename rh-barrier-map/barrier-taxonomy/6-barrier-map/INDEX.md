# R-Map · 2단계 장벽 지도 마감

2026-11-30 · **카드 6/6, 서로 다른 장벽의 Lean + 엄격 nanoda 인증 2/2.** 로드맵의 인증 대상 B1·B2·B3 중 B1a와 B2a가 기준을 충족한다. 이 판의 마감 대상은 여섯 논증의 적용 한계이며, 리만 제타함수의 영점 위치에 관한 새 추정은 없다. [로드맵과 종료 기준](../../README.md#활성-로드맵과-4개-작업-트랙)

| 카드 | 어느 단계에서 논증이 막히는가 | 근거 |
|---|---|---|
| [B1 · DH / Epstein](cards/B1-DH-Epstein.md) | 전역 반사식과 절대수렴만으로 오른쪽 영점을 배제할 수 없다. | 두 반사식과 $f_2$의 $\Re\rho>2$는 로컬 인증. B1b는 외부 정리, Berzai v2·Epstein은 문헌 |
| [B2 · Beurling](cards/B2-Beurling.md) | 양의 오일러곱과 정수 개수의 작은 오차가 함께 있어도 띠 안에 영점이 생긴다. | 같은 연속계의 $N(x)=x/4+3/4$와 $\rho=3/4$ 로컬 인증. 이산 DMV는 문헌 |
| [B3 · 고정길이 몰리파이어](cards/B3-Mollifier.md) | 고정 $\theta$에서 계수 최적화 후에도 임계선의 역함수 근사에 양의 평균제곱 오차가 남는다. | Radziwiłł 정리 1·명제 B |
| [B4 · 큰 값과 밀도](cards/B4-LargeValues.md) | 제곱합과 밀도 상계가 허용하는 예외 한 점을 배제하려면 추가 정보가 필요하다. | 집중 예시, Guth–Maynard 정리 1.1·1.2와 식 (1.4) |
| [B5 · de Bruijn–Newman](cards/B5-Newman.md) | 실제 커널에 가우스 감쇠를 조금이라도 가하면 비실영점이 존재한다. | Newman의 임계값과 Rodgers–Tao 정리 1, 섭동에 대한 따름명제 |
| [B6 · 창과 소수 절단](cards/B6-Truncation.md) | 유한 척도·초기 계수·작은 소수 재귀에서 무한 범위의 균등 상계로 넘어가는 단계가 남는다. | Plan A 동치와 교란 반례, Plan B 잔여, Plan C 대조군·유한 인증 |

## 마감에 집계한 영수증

| 실행 | 엄격 커널 검사 | `proofs.ndjson` SHA-256 |
|---|---:|---|
| [B1a 영수증](../rmap-b1a.5L40e8/RECEIPT.sha256) | 57,279개 선언, 오류 0 | `e84a678263c71957c61cf63bdc44f3d7588077e26f5b34cdf287b3ff23eae05c` |
| [B2a 영수증](../rmap-b2a.vJedXG/RECEIPT.sha256) | 48,412개 선언, 오류 0 | `c8459af5eb0c9fdcafe5261de63fa1eaf5afdf447b8bf31724bfb01186614a2d` |

기존 실행은 Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`에서 `-DwarningAsError=true`로 빌드했고 `native_decide` 없이 표준 세 공리 `propext`, `Classical.choice`, `Quot.sound`로 검사했다. 이번 마감에서는 두 원본 실행 디렉터리에서 각각 `shasum -a 256 -c RECEIPT.sha256`와 `shasum -a 256 -c SOURCE.sha256`를 실행해 모든 항목의 일치를 확인했다. 커널 수치는 기존 로그에서 확인했다. 별도 Gemini 실행에서 같은 증명 스트림 해시와 의미 감사 청정을 확인했다는 결과는 사용자 확인 기록이다. [B1a 빌드·공리·재현](../rmap-b1a.5L40e8/REPORT.md) · [B2a 빌드·공리·재현](../rmap-b2a.vJedXG/REPORT.md)

## 선택 항목 · 추후 Lean 인증

- **B3.** $a_1=1$인 길이 $L\ge1$의 복소 계수에서 $\sum_{m,n\le L}a_m\overline{a_n}/[m,n]\ge(\sum_{d\le L}\mu(d)^2/\varphi(d))^{-1}$를 실수 이차형식의 부등식으로 인증할 수 있다. $[m,n]$은 최소공배수다. $y_d=\sum_{d\mid m,\,m\le L} a_m/m$로 치환하면 왼쪽은 $\sum_d\varphi(d)|y_d|^2$이고 $\sum_d\mu(d)y_d=1$이므로 가중 Cauchy–Schwarz를 적용한다. 짧은 길이 변분 문제에서 나오는 한 이차형식까지가 범위이며, 실제 $\zeta$ 모멘트의 점근 전개는 추가 입력이다. [Radziwiłł, 명제 B의 증명](https://www.math.mcgill.ca/radziwill/molliff43.pdf)
- **B5.** $K_\varepsilon=e^{-\varepsilon u^2}\Phi$의 코사인 변환을 $H_{-\varepsilon}$와 직접 동일시하고, 임계값 특성과 $\Lambda\ge0$를 명시한 가정 아래 모든 $\varepsilon>0$에서 비실영점 존재를 도출하는 조건부 보조정리다. 문헌 입력을 포함한 범위를 정리 타입에 드러내야 한다. 두 후보 모두 2단계 완료 건수에서 제외한다.

## 다음 착수 순서

**1단계 임계선 도구 → 3단계 곡선 RH**를 제안한다. 1단계는 기존 제타 모멘트 작업과 B3의 길이·계수 정규화를 바로 대조할 수 있다. 첫 착수 관문에서 Hardy의 임계선 영점 무한성, Young 정리 1의 이동선 몰리파이드 2차 모멘트, 식 (1.1)의 영점 계수 부등식을 각각 외부 형식화와 대조한다. Hardy 결과는 재사용 여부를 따로 판단한다. 목표는 $\liminf_{T\to\infty}N_0(T)/N(T)>1/3$이며, 로드맵의 자급형 기준상 모멘트와 영점 계수 연결까지 미형식화 문헌 입력이 0개여야 한다. [Young, *A short proof of Levinson’s theorem*](https://arxiv.org/pdf/1002.4403)

다음으로 3단계에서는 유한체 위 타원곡선의 Hasse 상계 $|\#E(\mathbb F_q)-(q+1)|\le2\sqrt q$와 해당 곡선 제타함수의 영점 명제를 함께 대조한다. 어느 경로를 재사용할 수 있는지 확인한 뒤 곡선의 양성 논증이 정수 쪽에서 요구하는 대응물을 정리한다. 1단계의 최종 비율과 증명 경로가 이미 같은 일반성으로 형식화돼 있으면 중복 관문에서 3단계 검토로 바로 넘어간다. 다음 단계는 착수 순서 제안까지다.
