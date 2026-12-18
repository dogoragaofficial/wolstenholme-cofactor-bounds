#let stats = json("statistics.json")
#let ink = rgb("#192d3e")
#let accent = rgb("#006963")
#let calm = rgb("#52677b")
#let fog = rgb("#edf5f3")
#let rule = rgb("#bacccf")
#set document(title: "Cofactors and sparse digits in the converse of Wolstenholme’s theorem", author: "Mathias Lin research project")
#set page(paper: "a4", margin: (x: 23mm, top: 24mm, bottom: 23mm),
  header: context [#set text(size:8.3pt,fill:calm)
    #smallcaps[Number theory] #h(7pt) / #h(7pt) #smallcaps[Wolstenholme’s converse]
    #h(1fr) #smallcaps[Research manuscript] #v(3pt)#line(length:100%,stroke:0.5pt+rule)],
  footer: context [#line(length:100%,stroke:0.5pt+rule)#v(3pt)
    #text(size:8.3pt,fill:calm)[Mathias Lin research project #h(6pt) · #h(6pt) 18 December 2026]
    #h(1fr) #text(size:8.3pt,fill:ink)[#counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:11.8pt,lang:"en",fill:ink)
#set par(justify:true,leading:0.67em,spacing:1em)
#set heading(numbering:none)
#show heading.where(level:1): it => block(above:0pt,below:12pt)[#text(size:19.5pt,weight:"bold",fill:ink,it.body)]
#show heading.where(level:2): it => block(above:11pt,below:5pt)[#text(size:13pt,weight:"bold",fill:accent,it.body)]
#show link: it => text(fill:accent,it)
#show raw: set text(size:9pt)
#let tag(s) = text(size:9pt,weight:"bold",fill:accent,tracking:0.65pt,s)
#let boxclaim(name,body) = block(width:100%,inset:10pt,fill:fog,stroke:(left:2pt+accent),above:8pt,below:9pt,breakable:false)[#text(weight:"bold",fill:accent)[#name] #body]
#let note(body) = block(above:7pt,below:6pt)[#text(size:9.6pt,fill:calm,body)]
#let br() = pagebreak()
#let ref(url,txt) = link(url,txt)
#tag[RESEARCH IN NUMBER THEORY]
#v(6pt)
#text(size:25pt,weight:"bold",hyphenate:false)[Cofactors and sparse digits in the\ converse of Wolstenholme’s theorem]
#v(6pt)
#text(size:12.3pt,fill:accent)[Mathias Lin research project]
#v(2pt)
#text(size:10pt,fill:calm)[AI-assisted research draft  ·  18 December 2026  ·  For independent review]
#v(8pt)
For $n>=1$ and integers $r>=1$, put
$ B(n) = binom(2 n,n), quad w(n) = binom(2 n-1,n-1) = B(n)/2, quad
  C_r (n) : quad w(n) equiv 1 mod n^r. $
Wolstenholme’s theorem gives $C_3 (p)$ for every prime $p>=5$. The converse asks whether any composite can pass. We study a restricted global question and a complementary local one. A global pass requires agreement at every prime divisor. A local pass specifies just one prime power.

#boxclaim[Theorem A.][Suppose $p$ is any prime divisor of $n$ and $m=n slash p^(v_p (n))$. If $2<=m<=#stats.limit$, then
$ C_1 (n) space arrow.l.r.double space n = 27173, quad not C_2 (n), quad not C_3 (n). $
The same holds for $2<=m<=250$ except for $#stats.gaps$, which our certificates leave open.]

Hughes proved the conclusion through 140 in edition 6 of his preprint [1]. The extension has no upper bound on $p$, its exponent, or $n$. It does not depend on a search for Wolstenholme primes. We verify the original cofactor argument and add a table for the larger range. We also give a separate proof for 141.

== Two results about unbounded cofactors
For a prime $p$, consider $m$ whose base-$p$ digits are zeros and ones, with a one in position zero. Its *weight* $s$ is the number of ones. For $p>=5$ we give the full cubic residue in terms of just two counts of pairs of ones. This rules out weights 5 and 15 whenever $k r>=3$ for $n=m p^k$. At every odd prime and fixed $k$, all residues lifting $2^(s-1)$ occur modulo $p^3$ exactly when $s>=(3p-1)/2$.

At every odd prime, precision $E>=1$ and fixed $k>=0$, every lift modulo $p^E$ occurs once $s>=1+(E-1)(p-1)$. For $E>=3$ we save a further $(p-1)/2$ ones. A spare digit gives infinitely many representatives. Thus, for fixed $p$ and $k$, even the full local test at $p$ can leave arbitrarily large candidates.

#note[Theorems A through D below are proved in the accompanying Lean 4 sources. Auxiliary counting observations are identified separately. This is a draft with no claim of priority or independent human review. The unrestricted converse remains open.]

#br()
= 1  The cofactor reduction
Write $D_m=w(m)-1$. Throughout the cofactor classification, $n=m p^k$ with $k>=1$, $m>=2$ and $p$ prime to $m$. In particular the pure prime powers are outside the classification. Choosing another prime divisor of the same $n$ may change the cofactor.

== 1.1  Removing powers of the base prime
For an odd prime $p$, put $delta=1$ at $p=3$ and $delta=0$ otherwise. We recall Hughes’s form of Jacobsthal’s congruence [1, §2]. If $p^a divides n$ and $a>=1$, then
$ w(n) equiv w(n slash p) mod p^(3a-delta). $ 
Here and below fractions in a congruence have denominators prime to its modulus. In the product for $w(n)$ separate indices divisible by $p$. For the other indices $K={i:1<=i<n, p divides.not i}$ this gives
$ w(n)= w(n slash p) product_(i in K) (n+i)/i. $
The involution $i mapsto n-i$ permutes $K$, and $|K|$ is even. Insert the product of $(n-i)/i$, which is 1. The resulting product of $1-n^2/i^2$ reduces to $1-n^2 sum_(i in K)i^(-2)$ modulo $p^(3a)$. Modulo $p^a$, the indices form complete copies of the unit classes. Multiplication by 2 permutes them, giving $3 sum_(i in K)i^(-2) equiv 0$. This proves the claimed precision, including the loss of one power at 3.

Iterating gives $w(m p^k) equiv w(m) mod p^(3-delta)$. Hence
$ C_r (m p^k) quad ==> quad p^min(k r,3-delta) divides D_m. $ 
A second useful form, with $0<=d<=k$, is
$ w(m p^k) equiv w(m p^d) mod p^E quad "whenever" quad E + delta <= 3(d+1). $

== 1.2  Carries and the size of the prime
Lucas’s formula follows by expanding $(1+X)^N$ modulo a prime $q$ as the product of $(1+X^(q^i))^(N_i)$ over the digits of $N$. It gives $binom(N,K) equiv product_i binom(N_i,K_i) mod q$. For $B(n)$ the first carry in doubling $n$ makes one factor zero. Without carries the product is $product_i B(n_i)$. Equivalently, counting factors of $q$ in factorials gives
$ v_q (B(n))=sum_(i>=1) (floor(2n slash q^i)-2 floor(n slash q^i)). $
At 2 this equals the number of binary ones of $n$. An even integer with an odd factor greater than 1 therefore has even $w(n)$ and fails $C_1$. This covers $p=2$ and every even $m$ in Theorem A. For odd $p$ with $m<p<=2m$, doubling $m$ carries in base $p$. Then $p divides w(m)$, contradicting $p divides D_m$. The only remaining large primes exceed $2m$.

#br()
= 2  A proof with finite certificates
== 2.1  How the verification works
For every included odd $m$ in the new range we supply the complete prime factorization of $D_m$. Compute it independently using $w(m)=binom(2m,m)/2$. For every listed factor $p>2m$, verify $p^2 divides.not D_m$. Section 1 then forces $k=1$. At an odd prime divisor $q$ of $m$, record $w(m p) mod q$ by Lucas’s formula. A single value different from 1 rejects the pair. A carry often gives zero, but relying solely on carries would lose cases. For instance $m=169$, $p=677$ gives 5 modulo 13.

For $3<=p<m$, test all primes with $p divides.not m$ directly. Reject unless $p divides D_m$. In all rows from 141 to 250, $p^(3-delta) divides.not D_m$ for the eligible primes. Thus it suffices to test $k=1$ and, at $p>=5$ when $p^2 divides D_m$, also $k=2$. The only such square case in this interval is $(m,p)=(169,7)$. A Lucas witness at 13 rejects $169 dot 7^2$. The separate parity argument still applies to even rows.
#v(3pt)
#align(center)[#set text(size:10pt)
#table(columns:(auto,auto,auto,auto,auto,auto),align:center,inset:(x:7pt,y:5pt),
  stroke:(x:none,y:0.45pt+rule),fill:(x,y)=>if y==0 {fog},
  table.header([*Through*],[*Odd rows*],[*Large*],[*Carries*],[*Small, $k=1$*],[*Small, $k=2$*]),
  ..stats.tab.flatten().map(v=>[#v]))]
#note[Counts start at 141. The last line omits the gaps in Theorem A for large primes only. “Large” counts prime factors above $2m$. “Small” counts surviving odd-prime tests before the final witness, including even cofactors. Each row is cumulative.]

*Where the old theorem applies.* The 47 small-prime triples through 250 admit a second check. Parity removes 18. For 19 more, removing every copy of a different prime gives a cofactor between 2 and 140, and the integer differs from 27173. Each of the remaining ten has a carry when doubled in the base of some prime dividing $m$. For example, $209 dot 13=2717$ has digit 10 in position 1 in base 19. These counts describe the finite table. The Lean proof checks the cases directly.

== 2.2  Why the factors can be trusted
For every certified integer $N$, the data give a base $a$ and a factored divisor $F$ of $N-1$. Check $N<(F+1)^2$, $a^(N-1) equiv 1 mod N$ and, for every prime $q$ dividing $F$,
$ gcd(a^((N-1) slash q)-1,N)=1. $
If $l$ is a prime factor of $N$, the order of $a$ modulo $l$ divides $N-1$ and cannot divide $(N-1)/q$ for those $q$. Thus it is a multiple of $F$, and $l>=F+1>sqrt(N)$. This proves primality by contradiction if $N$ were composite. Each dependency is smaller, and small leaves use trial division. The two extension tables contain #stats.certs certificate entries. The largest certified row factor has #stats.maxdigits decimal digits.

The checker verifies every row product, primality, the key set and every witness, then applies the reduction to arbitrary $p,k$. This proves failure of $C_1$ on the added rows. Since $C_3$ implies $C_2$ and $C_2$ implies $C_1$, it remains to account for the original exception.

#br()
= 3  The boundary and the exception
== 3.1  Original interval
The original table [1, §4] supplies 139 factorizations and 647 Pocklington certificates. We checked them independently. Of 384 large-prime pairs, parity removes 206 and a prime divisor of the cofactor removes 176 by Lucas. The remaining pairs are $(9,37)$ and $(29,937)$. The first gives $w(333) equiv 7 mod 9$. The second gives $n=27173$. Lucas at the two distinct factors gives 1 at each, so $C_1$ holds. Direct evaluation gives $w(27173) equiv 117 mod 841$, ruling out $C_2$.

For $5<=p<m$ the independent enumeration gives 62 first-power cases, with four second powers, $(104,17)$, $(107,7)$, $(113,7)$ and $(137,17)$. All fail. At $p=3$ the 46 odd reduced rows fail for $k=1,2,3$ and have $w(3m) equiv.not 1 mod 81$. Section 1 with $d=1$ excludes all higher exponents. The parity and carry reductions exhaust the remaining cases. This proves Theorem A with the attached data. The original classification is also imported through a checked extraction of Hughes’s Lean proof.

== 3.2  A separate certificate at 141
#boxclaim[Proposition.][For every prime $p$ and every $k>=1$, $141 p^k$ fails $C_1$. Even $p=3,47$ are allowed here.]
Parity removes 2. For odd primes the reduction to $p divides D_141$ continues to hold even without coprimality. The exact product is
$ D_141 &= 641 dot 130927 dot 915900409 dot 10891209493 \ 
        &quad dot 12581038747 \ 
        &quad dot 17511815216449084992069483586440260783550302743. $
The six factors are distinct primes. Eleven complete predecessor certificates and trial division verify them separately from the interval proof. Squarefreeness gives $k=1$. For the five primes other than 641 one has $141p equiv 6 mod 9$, so the digit at position 1 in base 3 is 2. For 641 the remainder modulo 81 is 66, putting a 2 at position 3. Both imply a carry and $w(141p) equiv 0 mod 3$. This completes the proof.

#note[Provenance. Hughes’s §7 places 141 outside the stated interval. No distinct text of the proposed 141 argument was available with the supplied sources. This is a reconstruction and independent check of the claim. It cannot certify the wording or steps of an unseen proof.]

== 3.3  Why a radical test can fail
The candidate $m=243$, $p=2917$ gives $n=708831$. The residues of $w(n)$ are 1 at both 3 and 2917, yet 7 modulo 9. This rejects the candidate without completing the whole cofactor row. A pass at every distinct prime need not be a pass modulo their product with multiplicities.

#br()
= 4  A cubic formula for sparse digits
Fix a prime $p>=5$. Write
$ m=sum_(i=0)^t p^(x_i), quad 0=x_0 < x_1 < dots < x_t, quad s=t+1. $
Let $A$ and $H$ count pairs of ones at distances 1 and 2, respectively. All overlapping pairs count. In the word 111, for instance, $A=2$ and $H=1$. The counts refer to $m$, so the shift by $k$ does not change them.

#boxclaim[Theorem B.][For every $k>=0$, the residue of $w(m p^k)$ modulo $p^3$ is
$ F_t (A,H) = 2^t (1+p A+p^2 (H-A+binom(A,2))). $
If $s=5$ or $15$ and $k r>=3$, then $C_r (m p^k)$ fails. For $s=3$, already $k r>=1$ suffices.]

*Proof.* The shift can be removed by §1. To append a low one to a shorter word $u$, put $z=u p^g$, with $g>=1$. The elementary ratio used by Helou and Terjanian [2, Remark 10] gives
$ w(z+1)=2 w(z)(1+2z)/(1+z) equiv 2w(u)(1+z-z^2) mod p^3. $
At $g=1$ the multiplier after removing the 2 is $1+p+p^2(epsilon-1)$, with $epsilon$ the digit at position 1 of $u$. This inserts one adjacent pair and $epsilon$ pairs at distance two. At $g=2$ the factor is $1+p^2$. At $g>=3$ it is 1. Starting with $w(1)=1$, the products of two linear terms give the binomial term. This proves the formula by induction.

For a pass, reduction modulo $p$ forces $p divides 2^t-1$. At $t=2$ the difference is 3. At $t=4$ and $14$ use $15=3 dot 5$ and $16383=3 dot 43 dot 127$. At each possible prime, first solve $F_t (A,H) equiv 1 mod p^2$ for $A$ modulo $p$. Then solve modulo $p^3$ for $H$ using the resulting $A$. Here $t<p$, so there is no ambiguity in $A$.
#align(center)[#set text(size:10.4pt)
#table(columns:5,inset:(x:9pt,y:4pt),align:(center,center,center,center,left),
  stroke:(x:none,y:0.45pt+rule),fill:(x,y)=>if y==0 {fog},
  [*$s$*],[*$p$*],[*$A$*],[*$H$ mod $p$*],[*Contradiction*],
  [5],[5],[2],[4],[$H=t$ implies $A=0$],
  [15],[43],[6],[18],[$H>14$],
  [15],[127],[125],[124],[$A>14$])]
Each one except the lowest can end at most one pair at distance two. Equality $H=t$ requires the word to occupy positions $0,2,dots,2t$, justifying the first contradiction. The proof leaves the word width entirely free.

#br()
= 5  Exactly which lifts occur?
Fix $p>=5$ prime, $k>=0$ and $s=t+1$. There are $p^2$ residue classes modulo $p^3$ reducing to $2^t$ modulo $p$. Call these the allowed lifts. We ask how many ones suffice to realize all of them at the same weight.

#boxclaim[Theorem C.][Every allowed lift is attained exactly when $s>=(3p-1)/2$. Every allowed lift is attained by infinitely many distinct cofactors exactly when $s>=(3p+1)/2$.]

== 5.1  Counting pairs instead of words
Let $a=A$ and write $b=H$. A gap is the positive difference between successive occupied positions. A gap of at least 3 is *free* since increasing it leaves the two counts unchanged. For $0<=a<=t$ the possible $b$ are all integers in $[L_a,U_a]$, where
$ (L_a,U_a) = cases((0,t) & "if" a=0, (max(0,2a-t-1),t-1) & "if" a>0). $
The corresponding interval for a word having a free gap ends at $U_a-1$. An inverted interval is empty.

When $a=0$, count the gaps of length 2. Otherwise $a$ unit gaps form $u$ maximal runs. If $c$ gaps have length 2, then $b=a-u+c$. Here $1<=u<=min(a,t-a+1)$ and $0<=c<=t-a$. A free gap requires $c<t-a$. Conversely choose $u=max(1,a-b)$ and $c=b-a+u$. The stated endpoints give exactly the needed inequalities. Make one run of length $a-u+1$ and $u-1$ singleton runs. Insert one nonunit gap between runs, append the other nonunit gaps, and assign $c$ of them length 2, the rest length 3. With no free gap only finitely many words are possible.

== 5.2  Proof of the thresholds
Modulo $p^2$ the class fixes $a mod p$. For a fixed $a$, successive $b$ move by $2^t p^2$ modulo $p^3$, with exact period $p$. Take the least representative $0<=a<p$. If $a+p<=t$, its free interval already has at least $p$ entries. Indeed its size is $t$ at zero and $t-1$ otherwise. Thus larger representatives cannot add missing classes.

All classes require $t>=p-1$. The smallest interval then occurs at $a=p-1$, with size $min(t,2t-2p+3)$. For ordinary coverage this size must be at least $p$. For unbounded coverage it must be at least $p+1$. These inequalities give Theorem C. For example at $p=5$ all 25 lifts occur at weight 7, but only 24 have unbounded representatives. Weight 8 gives all 25 unboundedly.



#br()
= 6  Coverage at arbitrary precision
Now let $p$ be any odd prime, including 3. For $k>=0$ and $E>=1$, put $U=B(p^E)$. For a new high digit at gap $j$, the first interaction with the existing word occurs at digit $j$ of the residue. That single interaction can correct the next required digit while leaving all earlier ones unchanged.

#boxclaim[Theorem D.][For any $y equiv 2^t mod p$, if $t>=(E-1)(p-1)$ then some weight-$(t+1)$ cofactor $m$ satisfies $w(m p^k) equiv y mod p^E$. With strict inequality, such $m$ are unbounded. The shift $k$ is fixed throughout.]

== 6.1  The leading interaction
Let $x$ be the current nonempty word with highest digit at position $d$, allowing trailing zeros. Then $p^d<=x$ and $2x<3p^d$, by a geometric sum, also for $p=3$. Put $N=p^(d+j)$ for $j>=1$. Exact factorial cancellation gives
$ B(N+x) binom(N+x,x)^2 = B(N) B(x) binom(2N+2x,2x). $
In the product for the first binomial, factors $1+N/i$ are 1 modulo $p^(j+1)$ except at $i=p^d$. For the last binomial, factors $1+2N/i$ have two exceptions, $i=p^d$ and $2p^d$. This follows by stripping all powers of $p$ from the denominators. The three exceptional factors give the quotient
$ ((1+2p^j)(1+p^j))/(1+p^j)^2 equiv 1+p^j mod p^(j+1). $
The denominator is a unit. Section 1 implies $B(N) equiv U mod p^(j+1)$ whenever $E>=j$, since both exponents are at least $j$. Consequently,
$ B(N+x) equiv B(x) U (1+p^j) mod p^(j+1). $

== 6.2  Constructing the desired lift
Start at $x=p^k$ and let $q$ denote the number of unplaced ones, initially $t$. Track $Z=B(x) U^q$, initially $2y$ modulo $p$. For $j=1,dots,E-1$, assume $Z equiv 2y mod p^j$. A succession of $c$ new high digits at gap $j$ multiplies $Z$ by $(1+p^j)^c equiv 1+c p^j mod p^(j+1)$, since each step consumes one factor $U$. Choose $0<=c<p$ solving
$ c Z equiv (2y-Z) slash p^j mod p. $
The unit $Z$ ensures existence and uniqueness. At most $p-1$ digits are spent per stage. Fill unused slots with gaps at least $E$, which preserve the target modulo $p^E$. If any slot is left, the final gap can be arbitrarily large. Cancel 2 to finish.

#br()
= 7  Where local tests stop
== 7.1  Passing every digit at one prime
Fix an odd prime $p$, an exponent $k>=1$ and $r>=1$. Set $E=k r$ and $t=E(p-1)$. Then $2^t equiv 1 mod p$ by Fermat and $t$ is even. By Theorem D there are arbitrarily large odd cofactors $m$, prime to $p$, of the same weight $t+1$ with
$ w(m p^k) equiv 1 mod p^(k r). $
For $k r>=2$, choose instead $y=1+p^(k r-1)$. We obtain arbitrarily large odd composites that pass every earlier digit at $p$ but fail the last one required by $C_r$. Thus a local filter can fail as late as possible. A complete argument must also address the other prime factors.

== 7.2  An independent construction with fixed blocks
A second construction realizes targets congruent to 1 modulo $p$ at an unbounded sequence of cofactors. Its weight depends on the target. It needs no assumption on the order of 2 modulo $p^2$. For $b<p^(l+1)$ and $p^(l+E) divides X$, one has
$ B(X+b) equiv B(X) B(b) mod p^E. $
Indeed $binom(X+b,b) equiv 1$ by the product used in §6. The same holds for the doubled arguments if $2b<p^(l+1)$. Otherwise the doubled coefficient has precision at least $E-1$, and the carry at the cut gives $p divides B(b)$, supplying the missing power. The identity of §6 proves the claim. The gap cannot in general be shortened. With $X=p^j$, $j>=1$, the identity $(X+1)(B(X+1)-2B(X))=2X B(X)$ gives valuation exactly $j$.

The product rule also follows from Mellit and Vlasenko [12, Proposition 1(ii)]. Set $Lambda(z)=z^(-1)(1+z)^2$. Apply their congruence $l+1$ times to get
$ Lambda(z)^X equiv Lambda(z^(p^(l+1)))^(X slash p^(l+1)) mod p^E. $
Each step retains at least $E$ powers of $p$. Multiply by $Lambda(z)^b$ and take constant terms. Since the latter factor has exponents in $[-b,b]$ and $b<p^(l+1)$, only the constant terms can pair. Taking $b=0$ identifies the first constant term with $B(X)$ modulo $p^E$.

Separate blocks by a stride $g>=E+1$, using blocks 1 and $p+1$ in base $p$. Put $V=B((p+1)p^E)$ and $h=2(phi(p^2)-1)$, where $phi$ is Euler’s totient. By §1 and the one-digit recurrence, $U equiv 2$ and $V equiv 4(1+p)$ modulo $p^2$. Thus $G=V U^h equiv 1+p mod p^2$ by Euler’s theorem. The binomial expansion gives $G^(p^j) equiv 1+p^(j+1) mod p^(j+2)$ by induction, including $p=3$.

Use $a>=1$ high blocks $p+1$, then $h a$ single ones and one final low one, with shift $k$. The product rule and §1 give $w(m p^k) equiv w(p^k) G^a mod p^E$. Choose $a$ one digit at a time by the preceding power identity, starting at 1 and adding multiples of $p^j$ to correct digit $j+1$. The weight is $(h+2)a+1$ for every such stride, so increasing the stride gives unboundedly many cofactors.

#br()
= 8  Ternary digits and a better bound
== 8.1  Why 3 needs a correction
The unmodified formula of Theorem B fails in base 3. Already $w(4)=35 equiv 8 mod 27$, while the formula gives 17. For $p=3$, $t=s-1$ and the same two pair counts, the correct formula is
$ w(m 3^k) equiv F_t (A,H) + 2^t dot 9(t+bold(1)_(k>0)) mod 27. $

Here is a short derivation. Helou and Terjanian [2, Proposition 4] give $B(3a) equiv B(a)(1+9a) mod 27$. To see this directly, write $f(a)=product_(i=0)^(a-1)(3i+1)(3i+2)$, so $(3a)! = 3^a a! f(a)$. The relation $f(2a) equiv f(a)^2 (1+9a) mod 27$ follows by induction. Indeed, putting $h(i)=(3i+1)(3i+2)=2+9i(i+1)$, one checks
$ (1+9a)h(2a)h(2a+1) equiv (1+9(a+1)) h(a)^2 mod 27 $
by expansion and $a^3 equiv a mod 3$. Cancel the unit $f(a)^2$ to obtain the scaling relation.

While reading the word from high to low, each shift of a prefix $a$ introduces the scale factor $1+9a$, whether the next digit is zero or one. Appending a one gives the additional ratio in §4. Modulo 27 the scale factors multiply to 1 plus 9 times the number of shifts whose old units digit is one. That count is $t$ for $k=0$ and $t+1$ for $k>0$. Cross terms with a linear correction vanish. This proves the formula.

At fixed $t,k$ the extra term simply translates the allowed lifts. The interval argument of §5 works for $p=3$ as well, so Theorem C holds at every odd prime. Boundary multiplicities differ. At $p=3$, weight 4 hits all nine lifts but only seven occur infinitely often. At weight 5 all nine occur infinitely often.

== 8.2  Starting the lift at the cube
#boxclaim[Strengthening of Theorem D.][For every odd prime and $E>=3$ it suffices to have
$ t >= (3(p-1))/2 + (E-3)(p-1). $
Again a strict inequality guarantees infinitely many distinct cofactors per lift.]
Take $b=(3(p-1))/2$ and $q=t-b$. Since $U equiv 2 mod p$, choose the initial $b+1$ ones by Theorem C with $w(x) equiv y U^(-q) mod p^3$. The target reduces to $2^b$ as required. Start the construction of §6 at $j=3$. This saves $(p-1)/2$ ones and does not assert optimality above the cube.

#br()
= 9  More infinite exclusions
== 9.1  Exactly three ternary ones
Suppose $9 divides n^r$ and the ternary expansion of $n$ has exactly three ones, with any number of other digits. Then $C_r (n)$ fails. A digit 2 already forces a carry. With no twos, the criterion of Krattenthaler and Müller [3] for $w(n) equiv 1 mod 9$ is
$ s+2A equiv 1 mod 6, $
where $s$ counts ones and $A$ adjacent pairs. Indeed the scale factor at 3 is 1 modulo 9. Inserting a one after a zero multiplies $B$ by 2, and after a one by 8. Since 2 has order 6 modulo 9, the criterion follows. Equivalently the number $s-A$ of runs of ones is 1 modulo 3 and $s$ is odd.

Here $s=3$ forces $A=2$, hence $n=13 dot 3^k$ with $k>=1$. For $k r>=4$ the reduction of §1 gives $w(n) equiv w(39) equiv 28 mod 81$. Otherwise $k=1,2,3$ give residues $10,0,6$ respectively modulo 13. None passes. The modulo-9 criterion alone would have retained this family.

== 9.2  Reflecting at half a prime power
Let $p$ be an odd prime and $m,h,b>=0$ satisfy $2(m+h)+1=p^b$. With $B(0)=1$,
$ 16^h B(m) equiv (-1)^(m+h) B(h) mod p. $
If $b=0$ then $m=h=0$. For $b>0$ and $h<p$ first show $B(h)B(m+h) equiv 16^h B(m)$ by stepping down $h$. Indeed at step $h=u+1$, the congruence $2(m+h)+1 equiv 0$ gives $(2u+1)B(m+1) equiv 8(u+1)B(m)$. Combine with $(u+1)B(u+1)=2(2u+1)B(u)$ and cancel $u+1$. The sign follows from the alternating coefficients of $(1+X)^(p^b-1)$ modulo $p$.

For arbitrary $h$, the low digits of $m,h$ either sum to $(p-1)/2$ or both exceed it. In the latter case both central coefficients vanish. In the former, Lucas splits the low digits, and the higher digits satisfy the same relation at exponent $b-1$. Use Fermat and oddness of $p$ to recombine. This gives the identity without a size restriction on $h$.

If $C_r (m p^k)$ holds with $m,k,r>=1$, then $B(m) equiv 2 mod p$. Squaring forces $p divides 4 dot 256^h - B(h)^2$, a fixed nonzero integer for each $h$. At $h=0$ all $p>=5$ are excluded. At $h=1$ the only potential prime $p>=7$ is 17. Then $17^b equiv 1 mod 4$ makes the sign positive, but $32 equiv.not 2 mod 17$. Thus $h=1$ is excluded for $p>=7$. The prime $5$ with $m=b=k=r=1$ shows why the bound matters.

#br()
= 10  Limits and counterexamples
== 10.1  Tests which are too strong
The following examples separate the logical steps. They can be checked by the digit formulas or the factorial unit computation in the accompanying code.

#block(inset:9pt,fill:fog)[
*Two digits do not exclude five ones.* At $p=5$, $m=16281$ has ones at positions $0,1,2,4,6$. It gives $w(m) equiv 101 mod 125$. Thus it passes the local test modulo 25. At weight 15, one may take $p=43$ with positions $0,dots,6$ and $8,10,dots,22$. The residue 70263 modulo $43^3$ is 1 modulo $43^2$. Both examples require the third digit for the obstruction at the indicated prime.
]
*Seven ones can pass the cubic test locally.* Take $p=7$, $m=943993$ and $k=3$. The positions are $0,1,2,3,4,6,7$, giving $A=5$, $H=4$. The local residue is 1 modulo 343. Yet 17 divides $m$ and the residue there is zero. At $p=3$ five ones also need separate treatment. For $m=121$, $k=3$ we obtain 1 modulo 27 and 8 modulo 11.

*The bounded divisibility screen stops working.* For $m=701,737$ the differences $D_m$ are divisible by $7^3$. For $m=1093$ the difference is divisible by 9. In each case $p^4$ fails to divide $D_(m p)$, with $p=7,7,3$ respectively. Test the first three exponents directly at a prime of $m$ and use §1 with $d=1$ thereafter. This excludes all three families for $C_1$.

*The upper bound cannot simply disappear.* The mixed solution $2001341=787 dot 2543$ passes $C_1$. Taking $p=2543$ gives cofactor 787, so a theorem retaining only the exception 27173 cannot extend that far. The first unclassified cofactor in our table is not asserted to support a solution.

== 10.2  A shift in a published block argument
Berend and Harmse [4, pp. 37–38] prove unrestricted occurrence. Their displayed step for $u$ copies of a block $a$ uses the power $B(a)^u$. At precision $E$ and stride $g>=E+d$, $a<p^d$, the product given by §7 for $u>=1$ is instead
$ B(sum_(i=0)^(u-1) a p^(g i)) equiv B(a) B(a p^E)^(u-1) mod p^E. $
For $a=1,u=2$ the pairs $(p,E)=(3,3),(5,4)$ give $B(82) equiv 13 mod 27$ and $B(3126) equiv 504 mod 625$, rather than 4. The shifted factor agrees with $B(a)$ modulo $p^2$. If the latter is primitive modulo $p^2$, so is the shifted factor, whose powers therefore still traverse all units modulo $p^E$. These examples concern the displayed step, not the density theorem.

#br()
= 11  Relation to previous work
== 11.1  What the range adds
Hughes [1] treats every prime and every exponent through 140, including the branch $p<m$. We retain his definition and use his certified reduction. The bound #stats.limit is an extension of that method. No new analytic estimate for the largest prime divisor of $D_m$ is asserted.

Helou and Terjanian [2, Remark 12] report factorizations through 149 and describe cube divisors. For reduced cofactors 141 through 149 their observation at $p>=5$ already addresses $C_3$ and the high-exponent cases. A cube-free statement by itself does not test the remaining first and second powers. Hussein’s carry criterion [5] covers $81<m<243<2m$ at 3, including the full contiguous extension. Broughan, Luca and Shparlinski [6] study the distribution of composite solutions, a distinct question from certification of each cofactor.

Hughes’s conditional statement about pure prime powers uses the Wolstenholme-prime search of Booker, Hathi, Mossinghoff and Trudgian [7]. It is logically separate from Theorem A. For example $m=1$ allows the many prime squares passing $C_1$, so adding it to the interval would immediately break the statement.

== 11.2  What the digit theorems add
The factorial ratio, stabilization and carry tests have long precedents [1, 2, 8, 9]. In particular [2, Remark 10] gives the low-digit recurrence behind §4. Granville’s overlapping digit windows [8] and Rowland’s prime-square formula [10] explain why nearby digits matter. The ternary criterion in §9 is the established criterion of [3]. Mao and Sun [11] have closely related midpoint congruences.

Berend and Harmse [4, Theorem 1.1] already obtain every residue infinitely often when the index is unrestricted. Our question prescribes the base-$p$ alphabet, exact number of ones and lowest occupied position simultaneously. The results presented for review are the two-count reduction and exclusions, sharp thresholds for fixed weight at the cube, and an explicit weight sufficient at higher precision. A search including the terms “middle” and “central” binomial coefficients found related distribution results, but no matching statement in the sources checked. This does not establish priority.

== 11.3  The shift matters above the cube
A simple obstruction appears at the fifth ternary digit. Take $a=1+3+3^5=247$ and $b=1+3^5+3^6=973$. Both have weight 3, $A=1$ and $H=0$. Direct computation gives
$ w(a) equiv w(b) equiv 52, quad w(3a) equiv 115, quad w(3b) equiv 34 mod 243. $
Thus even with the two counts and weight fixed, the shifted residue is not a function of the old residue alone.

For $E>=4$, what is the least weight above which every allowed lift occurs at all weights, with $p$ and $k$ fixed? For a given weight one may cap every gap at $E$ without changing the residue by §§1 and 7. A residue occurs infinitely often precisely when a capped word for it has a gap of length $E$. At $p=3,E=6$ we evaluated all $6^5$ capped words of weight 6 for each of $k=0,1$. They give 243 and 241 different lifts, respectively. These counts are computational evidence, outside Lean. We do not claim a sharp threshold above the cube.

#br()
= 12  Verification and scope
== 12.1  Formal proof
The main entry point is #raw("Extension.lean"). Theorem A uses #raw("cofactor_checked") and #raw("cofactor_le_"+stats.limit). The independent theorem #raw("cofactor141_all") permits the two primes dividing 141 as well. Other key declarations are grouped below.

#block(inset:9pt,fill:fog)[
#set text(size:10.4pt)
*Theorem B*  #raw("Ones.formula"), #raw("Ones.exclude_five"), #raw("Ones.exclude_fifteen") \
*Theorem C*  #raw("Ones.odd_cubic_spectrum_iff"), #raw("Ones.odd_cubic_unbounded_iff") \
*Theorem D*  #raw("Weight.coverage"), #raw("Weight.improved"), #raw("Weight.fixed_weight") \
*Local examples*  #raw("Local.prescribe"), #raw("Local.last_digit"), #raw("radical_243")
]
The Lean proofs use the ordinary kernel. The 93 main declarations and the two checks in #raw("CollisionAudit.lean") use only subsets of propositional extensionality, classical choice and quotient soundness. The build audits the listed results and intermediate lemmas. The numerical input is data internal to the checked proofs. The independent Python replay uses exact integers, validates certificates in increasing order and rejects deliberately corrupted tables. The verification repository contains the complete factor and witness data required for Theorem A.

== 12.2  Separate numerical evidence
Hughes reports an exhaustive search to $2 times 10^13$ [1, Proposition 45]. Reproducing Theorem A does not require that search. An independent prime-power enumeration up to this limit gives 317613 odd composite prime powers, of which 317086 pass $C_1$. The first nonzero digits of $w(p)-1$ at the two special primes satisfy
$ w(p) equiv 1+c p^4 mod p^5, quad (p,c) in {(16843,3323),(2124679,1624374)}. $
We checked all nine reported mixed survivors of the test modulo the distinct prime divisors. Only 27173, 2001341 and 16024189487 pass $C_1$. All three fail $C_2$. The scan in §13 independently recovers the part of [7] needed here. The prime powers passing $C_2$ in range are precisely the two special squares. Neither passes $C_3$.

#align(center)[#set text(size:10pt)
#table(columns:4,align:(right,center,right,right),inset:(x:13pt,y:1.75pt),
  stroke:(x:none,y:0.35pt+rule),fill:(x,y)=>if y==0 {fog},
  table.header([*$n$*],[*First failed $r$*],[*$M$ dividing $n^r$*],[*$w(n) mod M$*]),
  ..stats.witnesses.flatten().map(v=>[#v]))]

#block(inset:8pt,fill:fog)[#set text(size:10.4pt)
*Independent replay.* The mixed scan finished all 3192 work units and found exactly the nine listed integers. Together with the prime-power checks this gives 317622 survivors of the distinct-prime test, 317089 composite passes at $C_1$, two at $C_2$ and none at $C_3$ through $2 times 10^13$. These are computational findings outside Lean.]

#note[Research record. Mathias Lin proposed the investigation. AI systems developed arguments, wrote drafts and code, and performed checks. This manuscript and its numerical interpretations have not been independently refereed. The attached audit and log distinguish formal declarations from numerical evidence and bibliographic assessments.]

#br()
= 13  Reproducing the empirical calculation
This section explains the algorithms behind §12.2. All counts here are computational. The proofs of Theorems A–D use none of them.

== 13.1  Mixed integers
Write $N=2 times 10^13$. Section 1 removes the even mixed integers. For $e>=2$ the odd-index factors in $w(2^e)/w(2^(e-1))$ are 1 modulo 4, so $w(2^e) equiv w(2) equiv 3 mod 4$. Separate the odd prime powers. For any remaining odd composite write $n=q u$ with $q$ its least prime factor. The integer $u$ can still contain $q$. By §1, to pass modulo $q$ all base-$q$ digits $d$ of $u$ must satisfy $d<=(q-1)/2$, and the product of $B(d)$ must equal 2 modulo $q$.

For $q^3<=N$ split $u$ into two digit strings. Group the low strings by coefficient product and parity. Match each high string to the complementary product and opposite parity. Keep $q<=u<=N/q$, strip further copies of $q$ and remove pure powers. Factor the remainder, enforce least factor $q$ and apply the digit test to the original $n$ at each other prime.

For $q^3>N$ the inequality $u<q^2$ forces $u$ prime. A carry in base $u$ rules out $q<u<=2q$, so $q<=sqrt(N/2)$. Match the two digits of $u$ as above, check primality and test at $u$. In both ranges unique digit decomposition gives complete coverage. For every survivor use exact factorial unit products at the prime powers dividing $n$, then test higher moduli as needed.

== 13.2  Checking the prime bases directly
For a prime $p>=11$, put $S=sum_(i=1)^(p-1)i^(-2)$ and $H_d=sum_(i=1)^(floor(p/d)) i^(-3)$. By §1, $w(p) equiv 1-p^2 S mod p^4$. For $a=2,3$ permute the units by $i mapsto a i-p floor(a i/p)$ and expand inverse squares modulo $p^2$. This gives
$ a(a^2-1) S equiv 2p sum_(i=1)^(p-1) floor(a i/p) i^(-3) mod p^2. $
Reflecting at $p$ yields $3 S equiv -p H_2$ and $6 S equiv -p H_3$ modulo $p^2$. Splitting into evens and odds by writing odd $i=p-2j$ gives $2H_4 equiv 9H_2$ and $H_6 equiv 7H_3+H_2 equiv 15H_2$ modulo $p$. Hence the classical short interval [7, (2.2)] suffices.
$ 63 (w(p)-1)/p^3 equiv -2 sum_(p/6<i<p/4) i^(-3) mod p. $
The scan tests 5 and 7 directly and evaluates 314109 interval sums through $floor(sqrt(N))=4472135$. Only 16843 and 2124679 give zero. Section 1 at $d=1$ preserves the two nonzero fourth digits modulo $p^5$ at every positive exponent, so only their squares can pass $C_2$. At 3 one has $w(3^e) equiv 10 mod 243$ for $e>=1$ by §1. For the $C_1$ count the only bases needing a fourth-power check satisfy $p^4<=N$.

#br()
= References and reading guide
#set text(size:11pt)
#set par(justify:false,spacing:1.04em)
The links point to primary papers or their public records. The accompanying literature notes discuss further sources, search limits and exact overlaps.

[1] T. B. Hughes. #ref("https://mathdiscoveries.org/results/wolstenholme-converse-prime-powers")[Converse of Wolstenholme’s Theorem: Prime-Power Elimination for Cofactors $2<=m<=140$ and Search to $2 times 10^13$]. Math Discoveries, edition 6, 13 December 2026. #ref("https://github.com/mathdiscoveries/wolstenholme-converse-prime-powers/tree/c12885bb3a15a79cc8cd978071dbd9ab3bdbd083")[Lean source at the revision used]. See §§2, 4, 5 and 7.

[2] C. Helou and G. Terjanian. #ref("https://doi.org/10.1016/j.jnt.2007.06.008")[On Wolstenholme’s theorem and its converse]. Journal of Number Theory 128 (2008), 475–499. Proposition 4 and Remarks 10 and 12.

[3] C. Krattenthaler and T. W. Müller. #ref("https://arxiv.org/abs/1401.1444")[Generalised Apéry numbers modulo 9]. Corollary 32(ii), pp. 19–20. See also their #ref("https://arxiv.org/abs/1308.2856")[earlier method for recursive sequences], Corollary 33.

[4] D. Berend and J. E. Harmse. #ref("https://doi.org/10.4064/aa-84-1-31-41")[On some arithmetical properties of middle binomial coefficients]. Acta Arithmetica 84 (1998), 31–41. Theorem 1.1 and #ref("https://matwbn.icm.edu.pl/ksiazki/aa/aa84/aa8413.pdf#page=8")[the repeated-block step on p. 38].

[5] S. Hussein. #ref("https://math.colgate.edu/~integers/s94/s94.pdf")[A note on the converse of Wolstenholme’s theorem]. Integers 18 (2018), A94. Proposition 1 and Corollary 1.

[6] K. A. Broughan, F. Luca and I. E. Shparlinski. #ref("https://math.colgate.edu/~integers/k41/k41.pdf")[Some divisibility properties of binomial coefficients and the converse of Wolstenholme’s theorem]. Integers 10 (2010), A41. Theorem 1 and Lemma 5.

[7] A. R. Booker, S. Hathi, M. J. Mossinghoff and T. S. Trudgian. #ref("https://arxiv.org/abs/2101.11157")[Wolstenholme and Vandiver primes]. Ramanujan Journal 58 (2022). Theorem 1.1.

[8] A. Granville. #ref("https://dms.umontreal.ca/~andrew/Binomial/intro.html")[Binomial coefficients modulo prime powers]. Organic Mathematics, CMS Conference Proceedings 20 (1997). Theorem 1.

[9] R. J. McIntosh. #ref("https://doi.org/10.4064/aa-71-4-381-389")[On the converse of Wolstenholme’s theorem]. Acta Arithmetica 71 (1995), 381–389.

[10] E. Rowland. #ref("https://arxiv.org/abs/2006.11701")[Lucas’ theorem modulo $p^2$]. Theorem 4.

[11] G.-S. Mao and Z.-W. Sun. #ref("https://arxiv.org/abs/1601.04782")[New congruences involving products of two binomial coefficients]. Proof of Theorem 1.1(ii).

[12] A. Mellit and M. Vlasenko. #ref("https://arxiv.org/pdf/1306.5811#page=4")[Dwork’s congruences for the constant terms of powers of a Laurent polynomial]. arXiv:1306.5811 (2013), §2, Proposition 1(ii), p. 4.

#v(6pt)
#tag[Reproducibility] \
Run the certificate replay and serial Lean build described in the repository README. Each run uses local data. The independent prime-base scan stops at 4472135. Hughes’s separate result for pure prime powers with base below $10^11$ uses [7]. No prime search is needed for Theorem A.
