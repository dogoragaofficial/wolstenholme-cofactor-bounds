// White-box arithmetic cross-checks for mixed.cpp. Build this file alone.
#define main mixed_entry_point
#include "mixed.cpp"
#undef main

static void check(bool ok, const char* message) {
    if (!ok) {
        std::fprintf(stderr,"FAIL: %s\n",message);
        std::exit(1);
    }
}

static U seed=0x70e69fa169bdc21fULL;
static U next_value() {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

// Compare the original binomial via Lucas, without the central-digit
// reflection, paired factors or reciprocal reduction used by the search.
// Remove a trailing zero of n by the base-p Lucas step (both low
// digits of 2n-1 and n-1 are p-1). This bounds the digit products.
static bool reference(U n, U p) {
    U m=n/p, a=2*m-1,b=m-1;
    U x=1,y=1;
    while (a || b) {
        const U top=a%p, bot=b%p;
        if (bot>top) return false;
        for (U j=1; j<=bot; ++j) {
            x=x*(top+1-j)%p;
            y=y*j%p;
        }
        a/=p;
        b/=p;
    }
    return x==y;
}

static bool trial_prime(U x) {
    for (U i=2;i<=x/i;i++) if (x%i==0) return false;
    return x>1;
}

int main() {
    Stats stats;
    U comparisons=0, residues=0, divisions=0;
    for (U k=0;k<200000;++k) {
        const I d=I(3+2*(next_value()%2200000));
        const Trial t(d);
        U v=next_value();
        for (U x:{v,v-v%d,~U(0),U(0)}) {
            check((x%d==0)==(x*t.inverse<=t.limit),"exact divisor inverse");
            ++divisions;
        }
        U m=3+2*(next_value()%(MAX_N/2-2));
        for (U p:{m,U(d)}) {
            Mod mod(p);
            for (U x:{v,v-v%p,~U(0),U(0),p,p-1,p+1}) {
                check(mod.reduce(x)==x%p,"reciprocal reduction");
                ++residues;
            }
        }
    }
    for (U p:std::vector<U>{3,5,7,11,13,17,29,37,47,53,97,787,937,2543,9973,
              69239,231433,1000003,2124679,2147483647ULL,4294967291ULL,
              4294967311ULL,10000000019ULL}) {
        check(trial_prime(p),"test modulus must be prime");
        for (U i=1;i<=2000;++i) {
            U m=1+next_value()%std::min<U>(MAX_N/p,5000);
            check(local(m*p,p,stats)==reference(m*p,p),"small digits");
            ++comparisons;
        }
        for (U m:{U(1),p/2-1,p/2,p/2+1,p+1,p/4,p/4+1,MAX_N/p}) {
            if (m && m<=MAX_N/p) {
                check(local(m*p,p,stats)==reference(m*p,p),"digit boundary");
                ++comparisons;
            }
        }
    }
    for (U n:{U(27173),U(2001341),U(16024189487ULL)}) {
        for (U q=3;q<=n/q;q+=2) if (n%q==0) {
            check(local(n,q,stats)&&local(n,n/q,stats),"known passing cases");
            break;
        }
    }
    std::printf("PASS: %llu reductions, %llu division checks, %llu local comparisons\n",
        (unsigned long long)residues,(unsigned long long)divisions,
        (unsigned long long)comparisons);
}

