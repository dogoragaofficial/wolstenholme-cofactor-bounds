// Exact mixed-composite Lucas prefilter for Hughes, ed. 6, Lemma 44.
// C++17, x64 GCC/Clang or MSVC. No probabilistic primality tests.
// Usage: mixed N [first_q last_q] or mixed N --worker. Bounds are inclusive.
// This checks w(n)=1 mod rad(n), not w(n)=1 mod n. Prime powers excluded.
// The least odd prime q divides n. We write n=q*m, retaining repeated q's.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#if defined(_MSC_VER)
#pragma warning(disable:4996)
#endif
#include <vector>
#if defined(_MSC_VER) && defined(_M_X64)
#include <intrin.h>
#endif

using U = std::uint64_t;
using I = std::uint32_t;
using Clock = std::chrono::steady_clock;
constexpr U MAX_N = 20000000000000ULL;

static U hi(U x, U y) {
#if defined(_MSC_VER) && defined(_M_X64)
    return __umulh(x, y);
#else
    return U((__uint128_t(x) * y) >> 64);
#endif
}

// For odd d >= 3, inv=floor(2^64/d). The estimated quotient errs
// downward by at most one for every unsigned 64-bit dividend.
struct Mod {
    U d, inv;
    explicit Mod(U p): d(p), inv(~U(0)/p) {}
    U reduce(U x) const {
        const U t = x - hi(x, inv)*d;
        return t < d ? t : t - d;
    }
    I power(U x, I k) const {
        U y = 1;
        while (k) {
            if (k & 1) y = reduce(y*x);
            x = reduce(x*x);
            k >>= 1;
        }
        return I(y);
    }
};

static U root(U x, I k) {
    U lo=0, hi=1;
    auto ok = [x,k](U z) {
        U a = 1;
        for (I j=0; j<k; ++j) {
            if (a > x/z) return false;
            a *= z;
        }
        return true;
    };
    while (ok(hi)) hi *= 2;
    while (lo+1 < hi) {
        U m = (lo+hi)/2;
        if (ok(m)) lo=m; else hi=m;
    }
    return lo;
}

// Exact division test for odd p. If inv*p=1 mod 2^64, then p | x
// precisely when (x*inv mod 2^64) <= floor((2^64-1)/p). Indeed in
// that case multiplying the wrapped quotient by p cannot overflow.
// Used only for finding factors, never as a probabilistic filter.
struct Trial {
    U inverse, limit;
    I p;
    explicit Trial(I d): inverse(d),limit(~U(0)/d),p(d) {
        for (int i=0; i<6; ++i) inverse*=2-inverse*d;
        if (inverse*d!=1) std::abort();
    }
};

struct Sieve {
    U limit;
    std::vector<U> composite;
    std::vector<I> primes;
    std::vector<Trial> divisors;
    explicit Sieve(U n, U cap): limit(cap), composite((cap>>7)+1,0) {
        composite[0] |= 1U;
        for (U p=3; p*p<=cap; p+=2)
            if (prime(p))
                for (U v=p*p; v<=cap; v+=2*p)
                    composite[v>>7] |= U(1) << ((v>>1)&63);
        for (U p=3; p*p<=n; p+=2)
            if (prime(p)) {
                primes.push_back(I(p));
                divisors.emplace_back(I(p));
            }
    }
    bool prime(U odd) const {
        return !(composite[odd>>7] & (U(1) << ((odd>>1)&63)));
    }
};

// For an odd prime p | n, the identity 2w(n)=binom(2n,n) and Lucas
// reduce the test to a product of digit coefficients modulo p.
// Compare numerator and denominator directly. Both are units after
// the no-carry test. No divisions occur in the inner product loops.
// Every digit d is <= n/p because p divides n. Thus each modular
// accumulator times a factor <= 2d is < 2n <= 4*10^13.
struct Stats {
    U primes=0, half=0, pairs=0, hits=0, digits=0, work=0, trials=0, local=0,lower=0;
    Clock::time_point start = Clock::now();
    void show(const char *branch) const {
        double seconds = std::chrono::duration<double>(Clock::now()-start).count();
        std::printf("%s q=%llu generated=%llu matches=%llu digit_scan=%llu "
                    "factor_trials=%llu extra_tests=%llu product_length=%llu "
                    "mixed=%llu lower=%llu seconds=%.3f\n",
                    branch, (unsigned long long)primes, (unsigned long long)half,
                    (unsigned long long)pairs, (unsigned long long)digits,
                    (unsigned long long)trials, (unsigned long long)local,
                    (unsigned long long)work, (unsigned long long)hits, (unsigned long long)lower, seconds);
        std::fflush(stdout);
    }
};

static bool local(U n, U p, Stats& st) {
    ++st.local;
    U m=n/p;
    if (m < p && 2*m >= p) return false;
    const Mod mod(p);
    U a=1,b=1,c=1,e=1;
    while (m) {
        U d=m%p;
        if (2*d >= p) return false;
        m/=p;
        // For h=(p-1)/2 the digit coefficient C_d equals
        // (-4)^d * binom(h,d) modulo p. Reflect to h-d when cheaper.
        // On this branch p<4d+1 and p*d<=N, so p^2<=4N.
        const U h=p/2;
        if (2*d>h) {
            a=mod.reduce(a*mod.power(mod.reduce(2*p-4),I(2*d-h)));
            d=h-d;
        }
        st.work += d;
        U j=1;
        // Fuse consecutive factors only when even the largest pair
        // times a residue is provably below 2^64.
        if (4*d*d<=mod.inv) {
            for (; j+3<=d; j+=4) {
                a=mod.reduce(a*((d+j)*(d+j+1)));
                b=mod.reduce(b*(j*(j+1)));
                c=mod.reduce(c*((d+j+2)*(d+j+3)));
                e=mod.reduce(e*((j+2)*(j+3)));
            }
        }
        for (; j+1<=d; j+=2) {
            a=mod.reduce(a*(d+j));
            b=mod.reduce(b*j);
            c=mod.reduce(c*(d+j+1));
            e=mod.reduce(e*(j+1));
        }
        if (j<=d) {
            a=mod.reduce(a*(d+j));
            b=mod.reduce(b*j);
        }
    }
    // For p > sqrt(n), d=n/p fits in one digit. Multiplying two
    // residues might overflow at a large p, so use modular doubling.
    auto mul = [&](U x,U y) {
        if (p<=0xffffffffULL) return mod.reduce(x*y);
        U z=0;
        while (y) {
            if (y&1) z = mod.reduce(z+x);
            x=mod.reduce(x+x);
            y>>=1;
        }
        return z;
    };
    return mul(a,c)==mod.reduce(2*mul(b,e));
}

static void record(U n, I q, Stats& st) {
    ++st.hits;
    st.lower += n<=1000000000000ULL;
    std::printf("hit %llu least=%u\n",(unsigned long long)n,q);
    std::fflush(stdout);
}

// When m is composite, trial division proves every remaining prime
// factor, in increasing order. The sieve may prove the remainder prime
// early, but a negative sieve query never discards a composite m.
static void finish(U m, I q, const Sieve& s, Stats& st) {
    const U n=U(q)*m;
    U t=m;
    while (t%q==0) t/=q;
    if (t==1) return;
    if (t<=s.limit && s.prime(t)) {
        if (t>q && local(n,t,st)) record(n,q,st);
        return;
    }
    for (const Trial& factor:s.divisors) {
        const I p=factor.p;
        if (U(p)*p>t) break;
        ++st.trials;
        if (t*factor.inverse>factor.limit) continue;
        if (p<q || !local(n,p,st)) return;
        do t/=p; while (t%p==0);
        if (t==1 || (t<=s.limit && s.prime(t))) break;
    }
    if (t>1 && (t<=q || !local(n,t,st))) return;
    record(n,q,st);
}

// Number of values 0..limit all of whose base-q digits are <= q/2.
static U count_good(U limit,I q) {
    U weight=1, count=0;
    const U h=q/2;
    do {
        U digit=limit%q;
        count = digit>h ? weight*(h+1) : digit*weight+(weight==1 ? 1 : count);
        weight*=h+1;
        limit/=q;
    } while (limit);
    return count;
}

struct Half { U value; I next; };

// A fold over carry-free numbers of a fixed width, bounded by limit.
// Starting the fold at 1 gives the central digit product. Starting at
// 2 and using inverse coefficients instead gives its target complement.
template<class Emit>
static void generate(U place, U limit, U value, I prod, const std::vector<I>& coeff,
                     I q, const Mod& mod, Emit& emit) {
    if (!place) { emit(value,prod); return; }
    I last=I(std::min<U>(q/2,(limit-value)/place));
    for (I d=0; d<=last; ++d)
        generate(place/q,limit,value+U(d)*place,I(mod.reduce(U(prod)*coeff[d])),
                 coeff,q,mod,emit);
}

static void small(U N, I q, const Sieve& s, Stats& st, I shard, I parts) {
    ++st.primes;
    const Mod mod(q);
    const I h=q/2;
    std::vector<I> coef(h+1,1), inverse(h+1,1);
    for (I d=1; d<=h; ++d) {
        // C_d / C_(d-1) = (4d-2)/d.
        coef[d]=I(mod.reduce(mod.reduce(U(coef[d-1])*(4*d-2))*mod.power(d,q-2)));
        inverse[d]=mod.power(coef[d],q-2);
    }
    const U limit=N/q;
    U split=1, cost=~U(0), cap=0;
    for (U pow=q,w=h+1; pow<=limit; pow*=q,w*=h+1) {
        U price=w+count_good(limit/pow,q);
        if (price<cost) { cost=price; split=pow; cap=w; }
        if (pow>limit/q) break;
    }
    std::vector<I> heads(2*q,0);
    std::vector<Half> entries;
    entries.reserve(cap+1);
    entries.push_back({0,0});
    auto low = [&](U v,I c) {
        ++st.half;
        const I ix=I(2*c+(v&1));
        entries.push_back({v,heads[ix]});
        heads[ix]=I(entries.size()-1);
    };
    generate(split/q,split-1,0,1,coef,q,mod,low);
    U highmax=limit/split, place=1;
    while (place<=highmax/q) place*=q;
    U index=0;
    auto high = [&](U v,I target) {
        // Only used when one prime needs several work units. Number
        // upper halves in deterministic order and partition by index.
        if ((index++ % parts)!=shard) return;
        ++st.half;
        const U base=split*v;
        // split is odd, so the two halves must have opposite parity.
        for (I i=heads[2*target+1-(v&1)]; i; i=entries[i].next) {
            U m=base+entries[i].value;
            if (m<q || m>limit) continue;
            ++st.pairs;
            finish(m,q,s,st);
        }
    };
    generate(place,highmax,0,2,inverse,q,mod,high);
}

// Above the cube root, q-rough m must be a prime strictly larger
// than q (the case m=q is a prime power). If m<=2q then adding q
// to itself carries in base m. Otherwise write m=a*q+b, 2<=a<q,
// 0<b<q. Only a,b<=q/2 and C_a*C_b=2 mod q need be visited.
struct Target { I a, value, next; };
struct Work { std::vector<I> suffix,heads; std::vector<Target> targets; };

static void large(U N,I q,const Sieve& s,Stats& st,Work& scratch) {
    const U limit=N/q;
    const I h=q/2;
    const I top=I(std::min<U>(h,limit/q));
    if (top<2) return;
    ++st.primes;
    const Mod mod(q);
    auto test=[&](I a,I b) {
        U m=U(a)*q+b;
        if (m>limit) return;
        ++st.pairs;
        if (s.prime(m) && local(m*q,m,st)) record(m*q,q,st);
    };
    // For top=2,3 compare product_{j=1..b} (4j-2) and a
    // scaled denominator b! by recurrences, without a table.
    if (top<=3) {
        I stop = top==2 ? I(std::min<U>(h,limit-2*U(q))) : h;
        st.digits+=stop;
        U num=1,den=1;
        for (I b=1; b<=stop; ++b) {
            num=mod.reduce(num*(4*b-2));
            den=mod.reduce(den*b);
            // C_2=6, C_3=20. Parity determines a.
            if (b&1) {
                if (3*num==den || 3*num==den+q || 3*num==den+2*q) test(2,b);
            } else if (top==3 && mod.reduce(10*num)==den) test(3,b);
        }
        return;
    }
    st.digits+=h;
    auto& suffix=scratch.suffix;
    suffix.resize(h+1);
    suffix[h]=1;
    for (I i=h; i; --i) suffix[i-1]=I(mod.reduce(U(suffix[i])*i));
    // f(b)=C_b * h! = [product_{j=1..b}(4j-2)] * suffix[b].
    // Store target 2*h!/C_a with parity a. Collisions use chaining.
    I size=16;
    while (size<8*top) size*=2;
    auto& heads=scratch.heads;
    heads.assign(2*size,0);
    auto& targets=scratch.targets;
    targets.clear();
    targets.push_back({0,0,0});
    U num=1;
    const U multiplier=mod.reduce(2*U(suffix[0])*suffix[0]);
    for (I a=1; a<=top; ++a) {
        num=mod.reduce(num*(4*a-2));
        if (a==1) continue;
        I f=I(mod.reduce(num*suffix[a]));
        I value=I(mod.reduce(multiplier*mod.power(f,q-2)));
        I ix=2*(value&(size-1))+(a&1);
        targets.push_back({a,value,heads[ix]});
        heads[ix]=I(targets.size()-1);
    }
    num=1;
    for (I b=1; b<=h; ++b) {
        num=mod.reduce(num*(4*b-2));
        I f=I(mod.reduce(num*suffix[b]));
        I ix=2*(f&(size-1))+1-(b&1);
        for (I j=heads[ix];j;j=targets[j].next)
            if (targets[j].value==f) test(targets[j].a,b);
    }
}

static U arg(const char* x) {
    U v=0;
    if (!*x) std::exit(2);
    for (;*x;++x) {
        if (*x<'0'||*x>'9'||v>(MAX_N-(*x-'0'))/10) std::exit(2);
        v=v*10+(*x-'0');
    }
    return v;
}

static void run(U n, U low, U high, I shard, I parts, U cube, const Sieve& s) {
    if (low<3 || high<low || !parts || shard>=parts ||
        (parts>1 && (low!=high || high>cube))) std::exit(2);
    std::printf("N=%llu q=[%llu,%llu] shard=%u/%u cube=%llu sieve=%llu\n",
        (unsigned long long)n,(unsigned long long)low,(unsigned long long)high,
        shard,parts,(unsigned long long)cube,(unsigned long long)s.limit);
    Stats a;
    for (I p:s.primes) if (low<=p && p<=high && p<=cube) small(n,p,s,a,shard,parts);
    a.show("small");
    Stats b;
    Work scratch;
    for (I p:s.primes) if (low<=p && p<=high && p>cube) large(n,p,s,b,scratch);
    b.show("large");
    std::puts("done");
    std::fflush(stdout);
}

int main(int argc,char** argv) {
    bool worker=argc==3 && !std::strcmp(argv[2],"--worker");
    if (argc!=2 && argc!=4 && !worker) {
        std::fprintf(stderr,"Usage: mixed N [first_q last_q] or mixed N --worker\n");
        return 2;
    }
    U n=arg(argv[1]);
    if (n<27) return 2;
    U cube=root(n,3);
    const U cap=std::max(n/(cube+1),std::min(n/3,U(50000000)));
    Sieve s(n,cap);
    if (worker) {
        unsigned int lo,hi,part,parts;
        while (std::scanf("%u %u %u %u",&lo,&hi,&part,&parts)==4)
            run(n,lo,hi,part,parts,cube,s);
    } else {
        U low=argc==4?arg(argv[2]):3;
        U high=argc==4?arg(argv[3]):root(n/2,2);
        run(n,low,high,0,1,cube,s);
    }
    return 0;
}
