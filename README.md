# First prime indices for counts from zero through fifty three in Huber’s sequence

## Original statement

Write $p_k$ for the $k$th prime, starting with $p_1=2$. For $k\ge 1$ let $C(k)$ be the number of primes $q<p_k$ for which $(p_k+q)/4$ is a prime integer. This requires $4\mid(p_k+q)$.

For each integer $n\ge0$ let $F(n)$ be the least positive index $k$ with $C(k)=n$. Set $F(n)=-1$ if no such index exists.

The values $F(0)$ through $F(53)$, read across successive rows, are

$1,3,7,21,37,50,52,78$

$96,115,129,144,167,174,222,237$

$252,268,271,280,273,354,421,420$

$419,466,463,505,528,546,615,545$

$663,620,636,656,640,659,747,752$

$738,741,892,879,889,916,938,949$

$915,1039,1063,1087,1076,1044$

In particular $F(0)=1$, $F(1)=3$ and $F(2)=7$. Each value specifies the index of a prime.

## Source or original work

Felix Huber supplied the first occurrence table, examples and Maple procedure in A397209, using his count from A397208. Jianing Song specified the missing value convention in the July revision.

## Definitions and assumptions

Count values start at $0$. Prime indices start at $1$. Each positive table entry must realize the stated count and exclude every earlier positive index.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

First occurrences in Felix Huber’s sequence of prime counts

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A397/A397209.seq

Paper 6b2ba8395291bc5a93a93fbe / 5 / root

SHA-256: 686945d6ffd4483c4bf714ad2c888f2ae6826a35be7715dba5e3575f851a9757

Felix Huber, OEIS A397209, revision eight, lines two through nine, table and three examples of first occurrences, with the offset specified on line twenty eight.

%S A397209 1,3,7,21,37,50,52,78,96,115,129,144,167,174,222,237,252,268,271,280,
%T A397209 273,354,421,420,419,466,463,505,528,546,615,545,663,620,636,656,640,
%U A397209 659,747,752,738,741,892,879,889,916,938,949,915,1039,1063,1087,1076,1044
%N A397209 a(n) is the smallest index k such that A397208(k) = n, or -1 if no such k exists.
%C A397209 It is conjectured that every nonnegative integer occurs in A397208.
%e A397209 a(0) = 1, since A397208(1) = 0.
%e A397209 a(1) = 3, since A397208(3) = 1 and this is the first occurrence of 1.
%e A397209 a(2) = 7, since A397208(7) = 2 and no earlier index has value 2.
