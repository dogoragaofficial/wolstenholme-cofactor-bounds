// C++17. Exact Wolstenholme-prime scan for sqrt(2*10^13).
// The interval is Stafford and Vandiver's, see docs/prime-scan.md.
// Output: prime p and sum(i^-3, p/6 < i < p/4) modulo p, for p >= 11.
// Isolated small primes 5 and 7 are tested by the Python checker.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#if defined(_MSC_VER) && defined(_M_X64)
#include <intrin.h>
#endif
using U = std::uint64_t;
struct Mod {
    U p, recip;
    explicit Mod(U q) : p(q), recip(~U(0)/q) {}
    inline U operator()(U n) const {
#if defined(_MSC_VER) && defined(_M_X64)
        U q=__umulh(n,recip);
#else
        U q=U((__uint128_t(n)*recip)>>64);
#endif
        U r=n-q*p;
        return r>=p ? r-p : r;
    }
    U power(U a, U k) const {
        U b=1;
        for (; k; k>>=1, a=(*this)(a*a))
            if (k&1) b=(*this)(b*a);
        return b;
    }
};
static U interval(unsigned p) {
    Mod reduce(p);
    U A=0,B=1;
    // Invariant A/B = sum so far. The largest cube is < 2^61.
    for (U i=p/6+1; i<=p/4; ++i) {
        const U u=reduce(i*i*i);
        A=reduce(A*u+B);
        B=reduce(B*u);
    }
    if (!B) std::abort();
    U v=reduce(A*reduce.power(B,p-2));
    if (reduce(B*v)!=A) std::abort();
    return v;
}
int main(int argc, char** argv) {
    const unsigned limit=argc==1 ? 4472135 : unsigned(std::strtoul(argv[1],nullptr,10));
    if (argc>2 || limit>4472135 || limit<11) return 2;
    std::vector<bool> composite(limit+1,false);
    for (unsigned p=2;p<=limit;++p) {
        if (composite[p]) continue;
        if (p<=limit/p)
            for(unsigned j=p*p; j<=limit; j+=p) composite[j]=true;
        if (p<11) continue;
        const unsigned v=unsigned(interval(p));
        if (std::printf("%u,%u\n",p,v)<0) return 1;
    }
    return std::fflush(stdout)==0 ? 0 : 1;
}
