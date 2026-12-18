// Poisson counts on a free Ising strip, with a known intervention region.
// forest.hpp is the unchanged implementation from tensor-cuts/explorations/frontier/08.
#include "forest.hpp"
#include <array>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>

using RNG = std::mt19937_64;
using Clock = std::chrono::steady_clock;
using Spins = std::vector<int>;
using Samples = std::vector<Spins>;
using Neighbors = std::vector<std::vector<int>>;
double elapsed(Clock::time_point t) {
    return std::chrono::duration<double, std::micro>(Clock::now()-t).count();
}
double uniform(RNG& r) { return (r()>>11)*0x1.0p-53; }
int spin(int z, int x) { return 2*((z>>x)&1)-1; }
#ifdef TINY_CHECK
constexpr int W=3, H=3, N=W*H, Q=1<<W;
#else
constexpr int W=10, H=32, N=W*H, Q=1<<W;
#endif
constexpr int pairs=128, blocks=64;
struct Data {
    Neighbors nb;
    Vec field, v;
    Spins counts;
    Data(): nb(N),field(N),v(N),counts(N) {
        RNG rng(20261216);
        auto edge=[&](int i,int j){ nb[i].push_back(j); nb[j].push_back(i); };
        for(int i=0;i<N;++i){
            int x=i%W,y=i/W;
            if(x) edge(i,i-1);
            if(y) edge(i,i-W);
            double exposure=.75+.05*((3*x+5*y)%11);
            bool high=(x-6)*(x-6)+.25*(y-12)*(y-12)<12 || (x<4 && y>23);
            double limit=std::exp(-exposure*(high?3:2)),p=uniform(rng);
            while(p>limit){ ++counts[i]; p*=uniform(rng); }
            field[i]=.5*(counts[i]*std::log(1.5)-exposure);
            if(2<=x && x<=6 && 9<=y && y<=18) v[i]=-.5*exposure;
        }
    }
};

// Transfer matrix factored into one binary kernel per bit of a row.
struct Transfer {
    double j,a,b;
    explicit Transfer(double J):j(J),a(std::exp(J)),b(std::exp(-J)){}
    void move(Vec& z,Vec* save=nullptr) const {
        for(int step=1;step<Q;step*=2){
            for(int t=0;t<Q;t+=2*step) for(int s=t;s<t+step;++s) {
                double m=z[s],p=z[s+step];
                z[s]=a*m+b*p; z[s+step]=b*m+a*p;
                if(save){
                    (*save)[s]=b*p/z[s];
                    (*save)[s+step]=a*p/z[s+step];
                }
            }
            if(save) ++save;
        }
    }
    void weights(const Vec& h,int y,Vec& pot) const {
        for(int s=0;s<Q;++s){
            double e=0;
            for(int x=0;x<W;++x)
                e+=spin(s,x)*(h[y*W+x]+(x?j*spin(s,x-1):0.));
            pot[s]=std::exp(e);
        }
    }
    // Differentiate the two transfer passes along v. A common scale
    // and its derivative cancel in the row marginal quotient.
    Vec response(const Vec& h,const Vec& v,Vec* mean=nullptr) const {
        std::vector<Vec> left(H),dleft(H);
        Vec pot(Q),f(Q,1.),df(Q),answer(N);
        for(int pass=0;pass<2;++pass){
            std::fill(f.begin(),f.end(),1.);
            std::fill(df.begin(),df.end(),0.);
            for(int k=0;k<H;++k){
                int y=pass?H-1-k:k;
                if(k){move(f);move(df);}
                if(!pass){left[y]=f;dleft[y]=df;}
                weights(h,y,pot);
                double norm=0,dnorm=0;
                std::array<double,W> sum{},dsum{};
                for(int s=0;s<Q;++s){
                    double slope=0;
                    for(int x=0;x<W;++x) slope+=spin(s,x)*v[y*W+x];
                    df[s]=(df[s]+slope*f[s])*pot[s]; f[s]*=pot[s];
                    if(pass){
                        double u=left[y][s]*f[s],du=dleft[y][s]*f[s]+left[y][s]*df[s];
                        norm+=u;dnorm+=du;
                        for(int x=0;x<W;++x){
                            sum[x]+=spin(s,x)*u;dsum[x]+=spin(s,x)*du;
                        }
                    }
                }
                if(pass) for(int x=0;x<W;++x){
                    double m=sum[x]/norm;
                    answer[y*W+x]=(dsum[x]-m*dnorm)/norm;
                    if(mean) (*mean)[y*W+x]=m;
                }
                double z=std::accumulate(f.begin(),f.end(),0.);
                for(int s=0;s<Q;++s){f[s]/=z; df[s]/=z;}
            }
        }
        return answer;
    }
};

struct Sampler {
    std::vector<Vec> undo;
    Vec cdf;
    Sampler(double j,const Vec& h):undo((H-1)*W,Vec(Q)),cdf(Q,1.) {
        Transfer t(j);Vec weight(Q);
        for(int y=0;y<H;++y){
            if(y) t.move(cdf,&undo[(y-1)*W]);
            t.weights(h,y,weight);
            for(int s=0;s<Q;++s) cdf[s]*=weight[s];
            double z=std::accumulate(cdf.begin(),cdf.end(),0.);
            for(double& a:cdf) a/=z;
        }
        std::partial_sum(cdf.begin(),cdf.end(),cdf.begin());cdf.back()=1.;
    }
    Spins draw(RNG& r) const {
        Spins out(N);
        int s=int(std::upper_bound(cdf.begin(),cdf.end(),uniform(r))-cdf.begin());
        for(int y=H-1;y>=0;--y){
            for(int x=0;x<W;++x) out[y*W+x]=spin(s,x);
            if(y) for(int x=W-1;x>=0;--x){
                int bit=1<<x;
                if(uniform(r)<undo[(y-1)*W+x][s]) s|=bit; else s&=~bit;
            }
        }
        return out;
    }
};

Vec empirical(const Samples& draws) {
    Vec ans(N);
    for(const Spins& s:draws)for(int i=0;i<N;++i) ans[i]+=s[i];
    for(double& z:ans) z/=draws.size();
    return ans;
}

// Conditional score fit of unknown unary fields using known pair couplings.
// A single pseudo-observation at neighbor sum zero and spin mean zero.
Vec fit(double j,const Neighbors& nb,const Samples& draws){
    Vec result(N);
    for(int i=0;i<N;++i){
        std::array<int,9> hist{};
        hist[4]=1;
        double target=0;
        for(const Spins& s:draws){
            int n=0;for(int u:nb[i]) n+=s[u];
            ++hist[n+4]; target+=s[i];
        }
        double lo=-8,hi=8;
        for(int it=0;it<32;++it){
            double x=(lo+hi)*.5,total=0;
            for(int n=-4;n<=4;++n) if(hist[n+4])
                total+=hist[n+4]*std::tanh(x+j*n);
            if(total<target)lo=x;else hi=x;
        }
        result[i]=.5*(lo+hi);
    }
    return result;
}

// Plug empirical magnetizations and couplings into the Bethe Hessian.
// Solve in row order with banded Cholesky. No true fields are passed in.
Vec bethe(double j,const Neighbors& nb,const Vec& v,const Vec& m,bool& failed) {
    std::vector<std::array<double,W+1>> L(N);
    Vec y(N),d(N);
    for(int i=0;i<N;++i){
        d[i]=std::sqrt(std::max(0.,1-m[i]*m[i]));
        y[i]=d[i]*v[i]; L[i][0]=1;
    }
    double t=std::tanh(2*j);
    for(int i=0;i<N;++i)for(int k:nb[i])if(k<i){
        double u=1-t*m[i]*m[k],b=t*d[i]*d[k];
        double r=b/(u+std::sqrt(std::max(0.,u*u-b*b)));
        L[i][0]+=r*r/(1-r*r); L[k][0]+=r*r/(1-r*r);
        L[i][i-k]=-r/(1-r*r);
    }
    for(int i=0;i<N;++i){
        for(int k=std::max(0,i-W);k<=i;++k){
            double a=L[i][i-k];
            for(int h=std::max(0,i-W);h<k;++h)a-=L[i][i-h]*L[k][k-h];
            if(i==k){
                if(!(a>1.e-12)){failed=true;return {};}
                L[i][0]=std::sqrt(a); y[i]/=L[i][0];
            }else{
                L[i][i-k]=a/L[k][0];y[i]-=y[k]*L[i][i-k];
            }
        }
    }
    for(int i=N-1;i>=0;--i){
        for(int k=i+1;k<=std::min(i+W,N-1);++k)y[i]-=y[k]*L[k][k-i];
        y[i]/=L[i][0];
    }
    for(int i=0;i<N;++i)y[i]*=d[i];
    return y;
}

Vec graph_estimator(double j,const Neighbors& nb,const Vec& v,const Samples& draws,
                    bool use_forest,int reps,RNG& rnd) {
    double r=std::tanh(2*j),p=-std::expm1(-4*j);
    Vec ans(N),diff(N);
    Vec m=empirical(draws);
    int n=int(draws.size());
    for(int sample=0;sample<n;sample+=2){
        for(int i=0;i<N;++i)diff[i]=draws[sample][i]-draws[sample+1][i];
        Graph g;g.reserve(N);
        if(j)for(int i=0;i<N;++i)if(diff[i])for(int k:nb[i])if(k<i && diff[k]){
            bool same=diff[i]==diff[k]; g.push_back({i,k,same?r:-r,same?p:0.});
        }
        auto open=[&](const Edge& e){return e.p>0 && uniform(rnd)<e.p;};
        for(int rep=0;rep<reps;++rep){
            Vec x=use_forest?forest(g,diff,v,open):exchange(g,diff,v,open);
            for(int i=0;i<N;++i)ans[i]+=x[i]-.5*diff[i]*diff[i]*v[i];
        }
    }
    for(int i=0;i<N;++i)ans[i]=ans[i]*2/(n*reps)+n*(1-m[i]*m[i])*v[i]/(n-1);
    return ans;
}
#ifdef TINY_CHECK
// Check every ordered sequence of row values against independently normalized
// Boltzmann weights. This evaluates the backward sampler law without Monte Carlo.
int main(){
    const Vec field{-.5,.2,.1,.7,.2,-.4,-.8,.4,-.15},v{0.,.5,-1.,0.,0.,.8,0.,0.,0.};
    for(double j:{0.,.12,.28,.38}){
        Sampler gen(j,field);
        Vec exact(1<<N),draw(1<<N);
        for(int z=0;z<(1<<N);++z){
            double logp=0;
            for(int i=0;i<N;++i){
                logp+=spin(z,i)*field[i];
                if(i%W)logp+=j*spin(z,i)*spin(z,i-1);
                if(i>=W)logp+=j*spin(z,i)*spin(z,i-W);
            }
            exact[z]=std::exp(logp);
            int s=z>>((H-1)*W);
            double p=gen.cdf[s]-(s?gen.cdf[s-1]:0.);
            for(int bit=(H-1)*W-1;bit>=0;--bit){
                int mask=1<<(bit%W);
                double plus=gen.undo[bit][s];
                if(spin(z,bit)>0){s|=mask;p*=plus;}
                else{s&=~mask;p*=1-plus;}
            }
            draw[z]=p;
        }
        double norm=std::accumulate(exact.begin(),exact.end(),0.);
        Vec mu(N),cross(N);
        double slope=0,err=0;
        for(int z=0;z<(1<<N);++z){
            double prob=exact[z]/norm;
            err=std::max(err,std::abs(prob-draw[z]));
            double b=0;
            for(int i=0;i<N;++i)b+=v[i]*spin(z,i);
            slope+=b*prob;
            for(int i=0;i<N;++i){
                mu[i]+=spin(z,i)*prob;cross[i]+=spin(z,i)*b*prob;
            }
        }
        Vec ref=Transfer(j).response(field,v);
        double gap=0;
        for(int i=0;i<N;++i)gap=std::max(gap,std::abs(cross[i]-slope*mu[i]-ref[i]));
        std::cout<<j<<"  "<<err<<"  "<<gap<<'\n';
        if(!(err<1.e-13 && gap<1.e-12))return 1;
    }
}
#else
int main(int argc,char** argv){
    bool audit=argc>1 && std::string(argv[1])=="audit";
    auto start=Clock::now();
    Data data;
    double input_us=elapsed(start);
    std::cout<<std::setprecision(15);
    if(audit)std::cout<<"J,i,count,h,v,mean,truth,fd,bethe_oracle\n";
    else std::cout<<"J,block,method,input_us,setup_us,sample_us,post_us,failed,loss_out,loss_all,signal_out,signal_all\n";
    const std::string names[]={"exchange1","forest1","exchange16","forest4","bethe","score","exact"};
    for(double j:{0.,.12,.28,.38}){
        Vec truth=Transfer(j).response(data.field,data.v);
        if(audit){
            Vec h1=data.field,h2=h1,m(N),m1(N),m2(N);
            double delta=1.e-5;
            for(int i=0;i<N;++i){
                h1[i]+=delta*data.v[i];h2[i]-=delta*data.v[i];
            }
            Transfer t(j);
            t.response(data.field,data.v,&m);t.response(h1,data.v,&m1);t.response(h2,data.v,&m2);
            bool fail=false;
            Vec oracle=bethe(j,data.nb,data.v,m,fail);
            for(int i=0;i<N;++i)
                std::cout<<j<<','<<i<<','<<data.counts[i]<<','<<data.field[i]<<','<<data.v[i]<<','
                         <<m[i]<<','<<truth[i]<<','<<(m1[i]-m2[i])/(2*delta)<<','
                         <<(fail?0.:oracle[i])<<'\n';
            if(fail)std::cerr<<"indefinite Bethe Hessian for exact means at "<<j<<"\n";
            continue;
        }
        for(int block=0;block<blocks;++block){
            RNG sampler(2026121700ULL+block+int(1.e5*j));
            start=Clock::now();
            Sampler generator(j,data.field);
            double setup_us=elapsed(start);
            start=Clock::now();
            Samples draws;draws.reserve(2*pairs);
            for(int s=0;s<2*pairs;++s)draws.push_back(generator.draw(sampler));
            double sample_us=elapsed(start);
            for(int turn=0;turn<7;++turn){
                int method=(turn+block)%7;
                start=Clock::now();
                Vec result;bool failed=false;
                if(method==4) {
                    result=bethe(j,data.nb,data.v,empirical(draws),failed);
                    if(failed)result=Transfer(j).response(fit(j,data.nb,draws),data.v);
                } else if(method==5) {
                    result=Transfer(j).response(fit(j,data.nb,draws),data.v);
                } else if(method==6)result=Transfer(j).response(data.field,data.v);
                else {
                    RNG bonds(55660000ULL+block+int(1.e5*j)+100000*method);
                    int reps=method<2?1:(method==2?16:4);
                    result=graph_estimator(j,data.nb,data.v,draws,method%2,reps,bonds);
                }
                double post_us=elapsed(start);
                double outer=0,all=0,sigout=0,sigall=0;
                for(int i=0;i<N;++i){
                    double err=result[i]-truth[i];
                    if(!std::isfinite(err))throw std::runtime_error("nonfinite response");
                    all+=err*err;sigall+=truth[i]*truth[i];
                    if(!data.v[i]){outer+=err*err;sigout+=truth[i]*truth[i];}
                }
                std::cout<<j<<','<<block<<','<<names[method]<<','<<input_us<<','
                         <<(method==6?0.:setup_us)<<','<<(method==6?0.:sample_us)<<','
                         <<post_us<<','<<failed<<','<<outer<<','<<all<<','<<sigout<<','<<sigall<<'\n';
            }
        }
    }
}
#endif
