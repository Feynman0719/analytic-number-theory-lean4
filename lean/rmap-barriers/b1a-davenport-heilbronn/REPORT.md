# R-Map B1a · 법 5 Davenport–Heilbronn 함수

2026-11-30. [영점 정리](B1a.lean) · [함수방정식](DHCompletion.lean) · [재현 스크립트](reproduce.sh) · [소스 해시](SOURCE.sha256)

**결과.** 두 전역 함수방정식과 지정한 열린 정사각형 안의 $f_2$ 영점 존재를 증명했다. [B1 장벽 카드](cards/B1-DH-Epstein.md)

## 증명과 수치 예산

1. 법 5 홀함수 공간에서 가법 푸리에 변환을 계산해 두 계수열의 고윳값 $-i(\pm\sqrt5)$를 얻었다. Mathlib의 홀수 주기 함수 완성 정리와 $5^{s/2}$ 정규화를 적용한다. 감마함수의 극에서도 성립하는 전역 등식이다. [삼각 항등식](Trig.lean) · [고유벡터와 반사식](DHCompletion.lean)
2. $S_{30}(s)=\sum_{n=1}^{30}a_{\kappa_-}(n)e^{-s\log n}$으로 둔다. $30$에서 계수 부분합은 $0$이고 이후 주기 내 부분합의 절댓값은 $3$ 이하이다. 부분합 공식으로 $\sigma=\Re s\ge9/4$, $|s|\le10$에서 $|f_2-S_{30}|\le 3|s|30^{-\sigma}/\sigma<1/120$이다. [부분합과 적분 표현](Tail.lean) · [급수 분할과 꼬리](Truncation.lean)
3. 각 $1\le n\le30$에서 $\log n$과 $e^{-c\log n}$의 유리수 근삿값을 검사한다. 로그는 후보값을 지수화해 검증하고 복소 지수는 인수를 16으로 나눠 Taylor 나머지를 제어한 뒤 16제곱한다. Python은 유리수 후보 표만 생성한다. Lean은 표의 각 행과 전체 합의 부등식을 커널의 유리수 연산으로 판정한다. [지수 오차 증명](ExpCert.lean) · [30개 행](Rows.lean) · [유리수 검증 조건](FiniteCert.lean)
4. 유리수 복소수 $A,B$에 대해 $|A|<1/10000$, $\Re B>4/5$, 그리고 $|d|\le1/20$일 때 $|S_{30}(c+d)-(A+Bd)|\le6/100000+2|d|^2$를 증명했다. $\partial Q$에서 $1/32\le |d|\le1/20$이다. 이 구간에서 $(4/5)|d|-2|d|^2$의 하한을 왼쪽 끝점에서 취하면 꼬리를 포함해 $|f_2|>14/1000$이 남는다. 중심에서는 $|f_2(c)|<9/1000$이다. 따라서 $1/100$을 비교값으로 삼아 $1/f_2$의 최대절댓값 원리를 적용한다. [행별 오차](Affine.lean) · [중심·경계·최종 정리](B1a.lean) · [BoxZero](BoxZero.lean)

## 재현

프로젝트 루트에서 아래 명령을 실행한다. 첫 단계에서 소스 해시와 고정 Mathlib 커밋을 확인하고 새 하위 폴더에 16개 로컬 모듈을 빌드한다. 고정 의존 패키지의 캐시를 재사용한다. 후보 표는 소스에 포함되어 있어 재생성 없이 재현할 수 있다.

```sh
sh .runs/rmap-b1a.5L40e8/reproduce.sh
```

## 검증 기록

Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`에서 빈 재현 디렉터리로부터 16개 모듈이 `-DwarningAsError=true` 빌드를 통과했다. 내보낸 15개 정리 각각의 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 허용 목록 밖 공리를 오류 처리하는 `nanoda_bin`이 의존 선언 57,279개를 오류 없이 검사했다. 재현 스크립트 종료 코드는 0이다. [빌드 목록](replay.8Us5nV/built.log) · [공리 출력](replay.8Us5nV/Check.log) · [독립 커널 로그](replay.8Us5nV/nanoda.log) · [검사 설정](kernel.json) · [내보낸 증명과 영수증 해시](replay.8Us5nV/RECEIPT.sha256)

B1b는 카드의 외부 선행 결과로 유지한다. B1a의 이번 결론은 원래 함수의 영점을 지정한 열린 상자 안에 국소화한 존재 정리다.
