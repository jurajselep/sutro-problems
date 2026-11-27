#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <vector>
using namespace std;
constexpr int tiers = 7, cuts = 225, roots = 144, numStates = 28;

struct State {
    int mask, first, count;
};
static vector<State> states;
static int gapCost[numStates][numStates];
static vector<int> after[numStates];

static void initialize() {
    for (int k=1; k<(1<<tiers); ++k) {
        int n=__builtin_popcount((unsigned)k);
        if(n<=2) states.push_back({k,__builtin_ctz((unsigned)k)+1,n});
    }
    for(int i=0;i<numStates;++i) {
        const auto [a, cheap, na]=states[i];
        for(int j=0;j<numStates;++j) {
            const auto [b, target, nb]=states[j];
            int missing=__builtin_popcount((unsigned)(b&~a));
            gapCost[i][j]=missing==2 ? cheap+min(cheap,target) : missing*cheap;
            if((a&b)==b) after[j].push_back(i);
        }
    }
}

extern "C" void price_histories(const double* prices, const int* begin, const int* end,
                                const int* reads, double* minima, int* choices) {
    if(states.empty()) initialize();
    double area[cuts][numStates];
    for(int k=0;k<cuts;++k)
        for(int j=0;j<numStates;++j) {
            double p=0;
            for(int t=0;t<tiers;++t)
                if(states[j].mask&(1<<t)) p+=prices[k*tiers+t];
            area[k][j]=p;
        }
    for(int r=0;r<roots;++r) {
        array<double,numStates> prior, next;
        int back[cuts][numStates];
        for(int j=0;j<numStates;++j)
            prior[j]=states[j].count==1 ? area[begin[r]][j]+reads[r*cuts+begin[r]]*states[j].first
                                        : numeric_limits<double>::infinity();
        for(int k=begin[r]+1;k<=end[r];++k) {
            for(int j=0;j<numStates;++j) {
                double best=numeric_limits<double>::infinity();
                int arg=0;
                if(k%2) {
                    for(int i : after[j])
                        if(prior[i]<best) { best=prior[i]; arg=i; }
                } else {
                    for(int i=0;i<numStates;++i) {
                        double v=prior[i]+gapCost[i][j];
                        if(v<best) { best=v; arg=i; }
                    }
                }
                back[k][j]=arg;
                next[j]=best+area[k][j]+reads[r*cuts+k]*states[j].first;
            }
            prior=next;
        }
        int j=min_element(prior.begin(),prior.end())-prior.begin();
        minima[r]=prior[j];
        for(int k=end[r];k>begin[r];--k) {
            choices[r*cuts+k]=states[j].mask;
            j=back[k][j];
        }
        choices[r*cuts+begin[r]]=states[j].mask;
    }
}
