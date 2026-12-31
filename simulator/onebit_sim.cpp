#include "exact_basis.hpp"
#include <chrono>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <unistd.h>

using Z = mpz_class;
using Q = mpq_class;
using Clock = std::chrono::steady_clock;

static void require(bool ok, const std::string& why) {
  if (!ok) throw std::runtime_error(why);
}
static std::string quoted(const std::string& s) {
  std::string r = "\"";
  for (unsigned char c : s) {
    if (c == '"' || c == '\\') { r += '\\'; r += char(c); }
    else if (c == '\n') r += "\\n";
    else if (c == '\r') r += "\\r";
    else if (c == '\t') r += "\\t";
    else if (c < 32) r += "?";
    else r += char(c);
  }
  return r + '"';
}
template<class T> static std::string numbers(const std::vector<T>& a) {
  std::ostringstream s; s << '[';
  for (size_t i=0;i<a.size();++i) { if (i) s << ','; s << +a[i]; }
  return s.str()+']';
}
template<class T> static std::string exact_strings(const std::vector<T>& a) {
  std::string s="[";
  for (size_t i=0;i<a.size();++i) { if(i) s+=','; s+=quoted(a[i].get_str()); }
  return s+']';
}
static std::string frequencies(const std::map<Z,Q>& a) {
  std::string s="{"; bool first=true;
  for (const auto& p:a) { if(!first) s+=','; first=false; s+=quoted(p.first.get_str())+':'+quoted(p.second.get_str()); }
  return s+'}';
}
static void atomic_write(const std::string& path,const std::string& value) {
  if(path.empty()) return;
  const auto tmp=path+".tmp."+std::to_string(getpid());
  { std::ofstream f(tmp); require(bool(f),"cannot open "+tmp); f<<value<<'\n'; require(bool(f),"write failed "+tmp); }
  require(std::rename(tmp.c_str(),path.c_str())==0,"rename failed "+path);
}
static size_t bit_length(const Z& x) { return x==0 ? 0:mpz_sizeinbase(x.get_mpz_t(),2); }
static size_t bit_length(size_t n) { size_t r=0; while(n){ ++r;n>>=1; } return r; }
struct RNG {
  uint64_t state;
  uint64_t next() { uint64_t z=(state+=0x9e3779b97f4a7c15ULL); z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31); }
  size_t below(size_t n) { require(n>0,"empty random range"); const uint64_t k=n, threshold=-k%k; uint64_t x; do{x=next();}while(x<threshold); return x%k; }
  template<class T> void shuffle(std::vector<T>& a) { for(size_t i=a.size();i>1;--i) std::swap(a[i-1],a[below(i)]); }
};
static uint64_t mix(uint64_t x) { RNG r{x};return r.next(); }
struct Options {
  size_t n=128,q=4,bits=64,u_mult=1,leaders=1;
  uint64_t seed=1;
  std::string graph="random_tree",inputs="balanced",task="frequency",mode="macro",audit="full",trace,progress;
};
static Options parse(int argc,char** argv) {
  Options o;
  for(int i=1;i<argc;++i) {
    std::string key=argv[i];
    if(key=="--help") { std::cout<<"onebit_sim --n N --seed S --graph FAMILY --inputs PATTERN --q Q --bits B --u-mult K --leaders K --task frequency|multiset|counting --mode macro|literal --audit full|light [--trace FILE] [--progress FILE]\n"; std::exit(0); }
    require(i+1<argc,"missing argument for "+key); std::string value=argv[++i];
    auto num=[&](){size_t used=0;require(!value.empty()&&value[0]!='-',"negative numeric argument");auto x=std::stoull(value,&used);require(used==value.size(),"invalid integer "+value);return x;};
    if(key=="--n")o.n=num();else if(key=="--seed")o.seed=num();else if(key=="--q")o.q=num();
    else if(key=="--bits")o.bits=num();else if(key=="--u-mult")o.u_mult=num();else if(key=="--leaders")o.leaders=num();
    else if(key=="--graph")o.graph=value;else if(key=="--inputs")o.inputs=value;else if(key=="--task")o.task=value;
    else if(key=="--mode")o.mode=value;else if(key=="--audit")o.audit=value;else if(key=="--trace")o.trace=value;else if(key=="--progress")o.progress=value;
    else throw std::invalid_argument("unknown argument "+key);
  }
  require(o.n>0&&o.n<=1000000,"n must be in 1..1000000");
  require(o.bits>0&&o.bits<=16384,"bits must be in 1..16384");
  require(o.u_mult>0&&o.u_mult<=std::numeric_limits<size_t>::max()/o.n,"invalid U multiplier");
  require(o.q>0&&o.q<=o.n,"q must be in 1..n");
  require(o.leaders<=o.n,"leaders exceeds population");
  require(o.task=="frequency"||o.task=="multiset"||o.task=="counting","unknown task");
  require(o.task=="frequency"||o.leaders>0,"multiset/counting needs a positive known leader count");
  require(o.mode=="macro"||o.mode=="literal","unknown mode");
  require(o.audit=="full"||o.audit=="light","unknown audit mode");
  require(std::set<std::string>{"equal","balanced","skewed","random","distinct"}.count(o.inputs),"unknown input pattern");
  require(std::set<std::string>{"path","ring","star","complete","rotating_star","random_tree","random_sparse","barbell","adaptive_ring"}.count(o.graph),"unknown graph family");
  return o;
}
static std::string spec_json(const Options& o) {
  std::ostringstream s;
  s<<"\"n\":"<<o.n<<",\"seed\":"<<o.seed<<",\"graph\":"<<quoted(o.graph)<<",\"inputs\":"<<quoted(o.inputs)
   <<",\"q\":"<<o.q<<",\"bits\":"<<o.bits<<",\"u_mult\":"<<o.u_mult<<",\"leaders\":"<<o.leaders
   <<",\"mode\":"<<quoted(o.mode)<<",\"audit\":"<<quoted(o.audit)<<",\"task\":"<<quoted(o.task);
  return s.str();
}

// Environment: every graph is simple, undirected, and connected by construction.
// Dynamic schedules use the physical logical clock. adaptive_ring additionally
// uses the current outgoing bits, a legal adaptive adversary in this model.
class Graph {
  size_t n_; uint64_t seed_; std::string family_;
 public:
  Graph(const Options& o):n_(o.n),seed_(o.seed),family_(o.graph){}
  std::vector<std::pair<size_t,size_t>> edges(const std::vector<uint8_t>& bits,const Z& t) const {
    std::vector<std::pair<size_t,size_t>> e;
    auto add=[&](size_t a,size_t b){if(a!=b)e.emplace_back(std::min(a,b),std::max(a,b));};
    if(n_==1) return e;
    RNG rng{mix(seed_^0x4752415048534545ULL)^mix(t.get_ui())};
    if(family_=="path"||family_=="ring") {for(size_t v=1;v<n_;++v)add(v-1,v);if(family_=="ring")add(n_-1,0);}
    else if(family_=="star"||family_=="rotating_star") {size_t c=family_=="star"?seed_%n_:rng.below(n_);for(size_t v=0;v<n_;++v)add(c,v);}
    else if(family_=="complete") {for(size_t u=0;u<n_;++u)for(size_t v=u+1;v<n_;++v)add(u,v);}
    else if(family_=="barbell") {
      size_t mid=n_/2;for(size_t u=0;u<n_;++u)for(size_t v=u+1;v<n_;++v)if((u<mid)==(v<mid))add(u,v);
      add(0,mid);
    } else {
      std::vector<size_t> p(n_);std::iota(p.begin(),p.end(),0);rng.shuffle(p);
      if(family_=="adaptive_ring") {
        std::stable_partition(p.begin(),p.end(),[&](size_t v){return bits[v]==0;});
        for(size_t v=0;v<n_;++v)add(p[v],p[(v+1)%n_]);
      } else {
        for(size_t i=1;i<n_;++i)add(p[i],p[rng.below(i)]);
        if(family_=="random_sparse")for(size_t i=0;i<2*n_;++i)add(rng.below(n_),rng.below(n_));
      }
    }
    std::sort(e.begin(),e.end());e.erase(std::unique(e.begin(),e.end()),e.end());return e;
  }
  struct Observation {std::vector<size_t> ones,degree;};
  Observation observe(const std::vector<uint8_t>& bits,const Z& t) const {
    Observation a{std::vector<size_t>(n_),std::vector<size_t>(n_)};
    if(family_=="complete") {
      size_t total=std::accumulate(bits.begin(),bits.end(),size_t(0));
      for(size_t v=0;v<n_;++v){a.ones[v]=total-bits[v];a.degree[v]=n_-1;}
    } else if(family_=="barbell"&&n_>1) {
      size_t mid=n_/2,lo=0,hi=0;for(size_t v=0;v<n_;++v)(v<mid?lo:hi)+=bits[v];
      for(size_t v=0;v<n_;++v){a.ones[v]=(v<mid?lo:hi)-bits[v];a.degree[v]=(v<mid?mid:n_-mid)-1;}
      a.ones[0]+=bits[mid];++a.degree[0];a.ones[mid]+=bits[0];++a.degree[mid];
    } else for(auto [u,v]:edges(bits,t)){a.ones[u]+=bits[v];a.ones[v]+=bits[u];++a.degree[u];++a.degree[v];}
    return a;
  }
};

struct Communication {
  const Options& o; Graph graph; size_t U; Z clock=0,floods=0,explicit_rounds=0; size_t dv_calls=0;
  Communication(const Options& x):o(x),graph(x),U(x.n*x.u_mult){}
  bool flood(std::vector<uint8_t> bits) {
    bool expected=std::any_of(bits.begin(),bits.end(),[](auto b){return b!=0;});
    ++floods;
    for(size_t round=0;round<U-1;++round) {
      auto a=graph.observe(bits,clock);std::vector<uint8_t> next(bits.size());
      for(size_t v=0;v<bits.size();++v)next[v]=(bits[v]||a.ones[v]>0);
      bits.swap(next);++clock;++explicit_rounds;
    }
    for(auto b:bits) require(bool(b)==expected,"Flood agreement/OR invariant");
    return bool(bits[0]);
  }
  static size_t blocks(size_t q,size_t ell) {return (q+1)*(ell+1)+1;}
  std::vector<Z> distinct(const std::vector<Z>& x) {
    ++dv_calls;require(x.size()==o.n,"DistinctValues population");
    std::set<Z> expected(x.begin(),x.end());require(*expected.begin()>0,"DistinctValues needs positive inputs");
    size_t ell=bit_length(*expected.rbegin());Z old=clock;
    if(o.mode=="macro") {
      size_t b=blocks(expected.size(),ell);floods+=Z((unsigned long)b);clock+=Z((unsigned long)b)*Z((unsigned long)(U-1));
      return {expected.begin(),expected.end()};
    }
    size_t discovered=0;std::vector<uint8_t> bits(o.n),remaining(o.n,1),candidate(o.n);
    for(;;) {
      for(size_t v=0;v<o.n;++v)bits[v]=bit_length(x[v])>discovered;
      if(!flood(bits))break;
      ++discovered;
    }
    require(discovered==ell,"discovery length invariant");std::set<Z> found;
    while(flood(remaining)) {
      candidate=remaining;Z y=0;
      for(size_t b=discovered;b-->0;) {
        for(size_t v=0;v<o.n;++v)bits[v]=candidate[v]&&mpz_tstbit(x[v].get_mpz_t(),b);
        if(flood(bits)) {
          mpz_setbit(y.get_mpz_t(),b);
          for(size_t v=0;v<o.n;++v)candidate[v]=candidate[v]&&mpz_tstbit(x[v].get_mpz_t(),b);
        }
      }
      require(found.insert(y).second,"duplicate extraction");bool exists=false;
      for(size_t v=0;v<o.n;++v)if(candidate[v]){require(x[v]==y,"bit race survivor invariant");remaining[v]=0;exists=true;}
      require(exists,"bit race empty winners");
    }
    require(found==expected,"DistinctValues output");
    require(clock-old==Z((unsigned long)blocks(expected.size(),ell))*Z((unsigned long)(U-1)),"DistinctValues exact clock");
    return {found.begin(),found.end()};
  }
  // At a ConstraintRound every old class has a holder and has agents outside it.
  // Its exact macro call is determined by distinct observed counts plus sentinel1.
  void count_call(const std::vector<size_t>& counts) {
    require(!counts.empty(),"empty observed class");++dv_calls;
    size_t ell=bit_length(counts.back()+2),b=blocks(counts.size()+1,ell);
    floods+=Z((unsigned long)b);clock+=Z((unsigned long)b)*Z((unsigned long)(U-1));
  }
};

struct RawRow {
  std::vector<long> values;std::vector<size_t> nonzero;
  explicit RawRow(std::vector<long> v):values(std::move(v)){for(size_t j=0;j<values.size();++j)if(values[j])nonzero.push_back(j);}
  void lift(const std::vector<size_t>& p){size_t old=values.size();for(size_t j=old;j<p.size();++j){values.push_back(values[p[j]]);if(values.back())nonzero.push_back(j);}}
};
static void check_witness(const std::vector<RawRow>& rows,const std::vector<Q>& q) {
  Z d=1;for(const auto& x:q)mpz_lcm(d.get_mpz_t(),d.get_mpz_t(),x.get_den_mpz_t());
  std::vector<Z> v(q.size());Z factor,sum;
  for(size_t j=0;j<q.size();++j){mpz_divexact(factor.get_mpz_t(),d.get_mpz_t(),q[j].get_den_mpz_t());mpz_mul(v[j].get_mpz_t(),factor.get_mpz_t(),q[j].get_num_mpz_t());}
  for(const auto& row:rows) {
    sum=0;
    for(size_t j:row.nonzero) {
      if(row.values[j]>0)mpz_addmul_ui(sum.get_mpz_t(),v[j].get_mpz_t(),row.values[j]);
      else mpz_submul_ui(sum.get_mpz_t(),v[j].get_mpz_t(),-row.values[j]);
    }
    require(sum==0,"raw constraint dot witness");
  }
}
static std::vector<Z> make_inputs(const Options& o) {
  if(o.task=="counting")return std::vector<Z>(o.n,Z(1));
  size_t q=o.inputs=="equal"?1:o.inputs=="distinct"?o.n:o.q;
  Z modulus=(Z(1)<<o.bits)-1;require(Z((unsigned long)q)<=modulus,"requested support exceeds positive input universe");
  RNG rng{o.seed^0x494e505554534545ULL};Z offset=0;
  for(size_t i=0;i<o.bits;i+=64){offset<<=64;offset+=Z((unsigned long)rng.next());}offset%=modulus;
  Z step=Z(1)<<(rng.next()%o.bits);std::vector<Z> support;support.reserve(q);
  for(size_t j=0;j<q;++j)support.push_back((offset+Z((unsigned long)j)*step)%modulus+1);
  std::vector<Z> x; x.reserve(o.n);
  for(size_t v=0;v<o.n;++v){size_t i=v<q?v:o.inputs=="skewed"?0:o.inputs=="random"?rng.below(q):v%q;x.push_back(support[i]);}
  rng.shuffle(x);require(std::set<Z>(x.begin(),x.end()).size()==q,"input support generator");return x;
}
static std::vector<uint8_t> make_leaders(const Options& o) {
  std::vector<uint8_t> b(o.n);std::fill_n(b.begin(),o.leaders,uint8_t(1));RNG r{o.seed^0x4c45414445525345ULL};r.shuffle(b);return b;
}
static std::string edge_json(const std::vector<std::pair<size_t,size_t>>& edges) {
  std::string s="[";bool first=true;for(auto [u,v]:edges){if(!first)s+=',';first=false;s+='['+std::to_string(u)+','+std::to_string(v)+']';}return s+']';
}

static std::string simulate(const Options& o) {
  auto begin=Clock::now(),last_progress=begin;Communication comm(o);
  auto original=make_inputs(o),encoded=original;auto leader=make_leaders(o);
  if(o.task!="frequency")for(size_t v=0;v<o.n;++v)encoded[v]=2*original[v]+leader[v];
  std::vector<Z> origins=comm.distinct(encoded);size_t m=origins.size(),initial=m;
  std::map<Z,size_t> ids;for(size_t j=0;j<m;++j)ids[origins[j]]=j;
  std::vector<size_t> labels(o.n);for(size_t v=0;v<o.n;++v)labels[v]=ids.at(encoded[v]);
  onebit::ExactBasis basis(m);std::vector<RawRow> raw;std::vector<std::string> trace;
  size_t iterations=0,max_num=0,max_den=0,checks=0;double solver_seconds=0,graph_seconds=0,audit_seconds=0;
  auto observe_q=[&](const std::vector<Q>& q){for(const auto& x:q){max_num=std::max(max_num,bit_length(x.get_num()));max_den=std::max(max_den,bit_length(x.get_den()));}};
  auto report_progress=[&](bool force){auto now=Clock::now();if(force||std::chrono::duration<double>(now-last_progress).count()>5){
    atomic_write(o.progress,"{\"schema_version\":1,\"status\":\"running\",\"pid\":"+std::to_string(getpid())+",\"n\":"+std::to_string(o.n)+",\"rank\":"+std::to_string(basis.rank())+",\"classes\":"+std::to_string(m)+",\"rounds\":"+quoted(comm.clock.get_str())+",\"elapsed_seconds\":"+std::to_string(std::chrono::duration<double>(now-begin).count())+"}");last_progress=now;}};
  report_progress(true);
  while(basis.rank()+1<m) {
    report_progress(false);Z before=comm.clock;size_t old=m;auto old_labels=labels;
    auto t=Clock::now();auto q=basis.witness();solver_seconds+=std::chrono::duration<double>(Clock::now()-t).count();observe_q(q);
    std::vector<uint8_t> selected(m),bits(o.n);std::vector<size_t> selected_ids;
    for(size_t j=0;j<m;++j)if(q[j]>0){selected[j]=1;selected_ids.push_back(j);}
    require(!selected_ids.empty()&&selected_ids.size()<m,"proper progress set");++checks;
    t=Clock::now();if(o.audit=="full")check_witness(raw,q);audit_seconds+=std::chrono::duration<double>(Clock::now()-t).count();
    for(size_t v=0;v<o.n;++v)bits[v]=selected[labels[v]];
    t=Clock::now();auto observation=comm.graph.observe(bits,comm.clock);graph_seconds+=std::chrono::duration<double>(Clock::now()-t).count();
    std::vector<size_t> h(o.n);size_t left=0,right=0;
    for(size_t v=0;v<o.n;++v){h[v]=bits[v]?observation.degree[v]-observation.ones[v]:observation.ones[v];require(h[v]<o.n,"opposite count out of range");(bits[v]?left:right)+=h[v];}
    require(left==right&&left>0,"connected cut balance/nonzero");++checks;++comm.clock;++comm.explicit_rounds;
    std::vector<std::vector<size_t>> observed(old);for(size_t v=0;v<o.n;++v)observed[labels[v]].push_back(h[v]);
    std::vector<size_t> parent(old),counts(old);std::iota(parent.begin(),parent.end(),0);
    std::vector<std::vector<size_t>> child(old);
    for(size_t x=0;x<old;++x) {
      auto& obs=observed[x];std::sort(obs.begin(),obs.end());obs.erase(std::unique(obs.begin(),obs.end()),obs.end());require(!obs.empty(),"missing compact class");
      if(o.mode=="literal") {
        std::vector<Z> values(o.n,Z(1));for(size_t v=0;v<o.n;++v)if(labels[v]==x)values[v]=Z((unsigned long)(h[v]+2));
        auto found=comm.distinct(values);require(found.size()==obs.size()+1&&found[0]==1,"constraint sentinel decoding");
        for(size_t k=0;k<obs.size();++k)require(found[k+1]==Z((unsigned long)(obs[k]+2)),"constraint count-set agreement");
      }else comm.count_call(obs);
      counts[x]=obs[0];child[x].push_back(x);
      for(size_t k=1;k<obs.size();++k){child[x].push_back(parent.size());parent.push_back(x);counts.push_back(obs[k]);}
    }
    m=parent.size();require(m<=o.n,"too many refined classes");
    for(size_t v=0;v<o.n;++v){size_t x=old_labels[v];size_t k=std::lower_bound(observed[x].begin(),observed[x].end(),h[v])-observed[x].begin();labels[v]=child[x][k];}
    std::vector<size_t> masses(m);std::vector<long> row(m);for(size_t v=0;v<o.n;++v)++masses[labels[v]];
    for(size_t j=0;j<m;++j){require(masses[j]>0,"noncompact refined labels");row[j]=selected[parent[j]]?long(counts[j]):-long(counts[j]);}
    for(size_t j=old;j<m;++j)origins.push_back(origins[parent[j]]);
    for(size_t v=0;v<o.n;++v) {
      require(parent[labels[v]]==old_labels[v]&&counts[labels[v]]==h[v]&&origins[labels[v]]==encoded[v],"refinement/origin invariant");
    }
    ++checks;
    long balance=0;for(size_t j=0;j<m;++j)balance+=row[j]*long(masses[j]);require(balance==0,"new constraint validity");++checks;
    t=Clock::now();basis.lift(parent);basis.append(row);solver_seconds+=std::chrono::duration<double>(Clock::now()-t).count();++iterations;
    require(basis.rank()==iterations&&basis.rank()<m&&iterations<o.n,"rank/progress/iteration invariant");++checks;
    t=Clock::now();
    if(o.audit=="full") {
      for(auto& r:raw) r.lift(parent);
      raw.emplace_back(row);
      for(const auto& r:raw){long z=0;for(size_t j:r.nonzero)z+=r.values[j]*long(masses[j]);require(z==0,"lifted raw constraint validity");}
      require(basis.annihilates(masses),"integer echelon mass invariant");++checks;
    }
    audit_seconds+=std::chrono::duration<double>(Clock::now()-t).count();
    if(!o.trace.empty())trace.push_back("{\"clock_before\":"+quoted(before.get_str())+",\"labels_before\":"+numbers(old_labels)+",\"selected\":"+numbers(selected_ids)+",\"witness\":"+exact_strings(q)+",\"h\":"+numbers(h)+",\"parent\":"+numbers(parent)+",\"counts\":"+numbers(counts)+",\"labels_after\":"+numbers(labels)+",\"row\":"+numbers(row)+",\"clock_after\":"+quoted(comm.clock.get_str())+",\"test_edges\":"+edge_json(comm.graph.edges(bits,before))+"}");
  }
  require(basis.rank()+1==m,"final rank");auto t=Clock::now();auto y=basis.normalized();solver_seconds+=std::chrono::duration<double>(Clock::now()-t).count();observe_q(y);
  std::vector<size_t> masses(m);for(auto j:labels)++masses[j];
  std::map<Z,Q> frequency;std::map<Z,size_t> actual;
  for(const auto& x:encoded)++actual[x];
  for(size_t j=0;j<m;++j){Q expected(Z((unsigned long)masses[j]),Z((unsigned long)o.n));expected.canonicalize();require(y[j]==expected,"final normalized class mass");frequency[origins[j]]+=y[j];}
  require(frequency.size()==actual.size(),"final frequency support");
  for(const auto& p:actual){Q e(Z((unsigned long)p.second),Z((unsigned long)o.n));e.canonicalize();require(frequency.at(p.first)==e,"final exact input frequency");}++checks;
  if(o.audit=="full")check_witness(raw,y);
  Q population=0;std::map<Z,Q> multiplicities;
  if(o.task!="frequency") {
    Q leader_frequency=0;for(const auto& p:frequency)if(mpz_odd_p(p.first.get_mpz_t()))leader_frequency+=p.second;
    require(leader_frequency>0,"zero leader frequency");population=Q((unsigned long)o.leaders)/leader_frequency;require(population==Z((unsigned long)o.n),"recovered population");
    for(const auto& p:frequency)multiplicities[p.first/2]+=population*p.second;
    std::map<Z,size_t> expected;for(const auto& x:original)++expected[x];require(expected.size()==multiplicities.size(),"multiset support");
    for(const auto& p:expected) {
      require(multiplicities.at(p.first)==Z((unsigned long)p.second),"exact multiplicity");
    }
    ++checks;
  }
  size_t input_max_bits=bit_length(*std::max_element(encoded.begin(),encoded.end()));
  Z zn((unsigned long)o.n),zu((unsigned long)comm.U);
  Z bound=5*zu*zn*Z((unsigned long)input_max_bits)+11*zu*zn*(zn-1)*Z((unsigned long)bit_length(o.n+1));
  require(comm.clock<=bound,"complete communication round bound");++checks;
  require(m-initial<=o.n-initial,"total fresh labels bound");++checks;
  if(!o.trace.empty()) {
    std::string tr="{\"schema_version\":1,\"original_inputs\":"+exact_strings(original)+",\"encoded_inputs\":"+exact_strings(encoded)+",\"leaders\":"+numbers(leader)+",\"U\":"+std::to_string(comm.U)+",\"steps\":[";
    for(size_t i=0;i<trace.size();++i){if(i)tr+=',';tr+=trace[i];}
    tr+="],\"final_labels\":"+numbers(labels)+",\"final_origins\":"+exact_strings(origins)+",\"final_solution\":"+exact_strings(y)+",\"frequency\":"+frequencies(frequency)+",\"final_clock\":"+quoted(comm.clock.get_str())+"}";atomic_write(o.trace,tr);
  }
  double elapsed=std::chrono::duration<double>(Clock::now()-begin).count();
  std::ostringstream result;result.precision(12);
  result<<"{\"schema_version\":1,\"status\":\"passed\",\"checks_passed\":true,"<<spec_json(o)
    <<",\"rounds\":"<<quoted(comm.clock.get_str())<<",\"round_bound\":"<<quoted(bound.get_str())<<",\"flood_calls\":"<<quoted(comm.floods.get_str())
    <<",\"explicit_rounds\":"<<quoted(comm.explicit_rounds.get_str())<<",\"distinct_calls\":"<<comm.dv_calls<<",\"iterations\":"<<iterations
    <<",\"initial_classes\":"<<initial<<",\"peak_classes\":"<<m<<",\"final_classes\":"<<m<<",\"rank\":"<<basis.rank()
    <<",\"max_num_bits\":"<<std::max(max_num,basis.max_bits())<<",\"max_den_bits\":"<<max_den<<",\"input_max_bits\":"<<input_max_bits
    <<",\"invariant_checks\":"<<checks<<",\"elapsed_seconds\":"<<elapsed<<",\"solver_seconds\":"<<solver_seconds<<",\"graph_seconds\":"<<graph_seconds<<",\"audit_seconds\":"<<audit_seconds
    <<",\"accelerated_flood\":"<<(o.mode=="macro"?"true":"false")<<",\"population\":"<<quoted(population.get_str())<<",\"frequency\":"<<frequencies(frequency)<<",\"multiplicities\":"<<frequencies(multiplicities)<<"}";
  atomic_write(o.progress,result.str());return result.str();
}
int main(int argc,char** argv) {
  try {auto o=parse(argc,argv);std::cout<<simulate(o)<<'\n';return 0;}
  catch(const std::exception& e) {std::cerr<<"simulation failed: "<<e.what()<<'\n';std::cout<<"{\"schema_version\":1,\"status\":\"failed\",\"checks_passed\":false,\"error\":"<<quoted(e.what())<<"}\n";return 2;}
}
