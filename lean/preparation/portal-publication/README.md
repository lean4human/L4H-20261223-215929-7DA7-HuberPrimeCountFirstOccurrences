# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    First prime indices for counts from zero through fifty three in Huber’s sequence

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
