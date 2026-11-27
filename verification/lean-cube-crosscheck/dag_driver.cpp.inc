#include <fstream>
#include <map>
#include <string>
struct Node { char op; I a,b; V constant; };
struct Program { vector<Node> code; size_t root; };
map<string,Program> programs;
V opposite(V a){return -a;}
D opposite(D a){return c(0)-a;}
V maximum(V a,V b){return interval_max(a,b);}
D maximum(D a,D b){return opposite(mn(opposite(a),opposite(b)));}
V rootOp(V x){return root_v(x);}
D rootOp(D){abort();}
template<class T> T ev(const Program& p, const array<T,3>& vars){
    static vector<T> slots;
    if(slots.size()<p.code.size())slots.resize(p.code.size());
    for(size_t i=0;i<p.code.size();i++){
        const auto& n=p.code[i];
        switch(n.op){
        case 'c': slots[i]=T(n.constant);break;
        case 'v': slots[i]=vars[n.a];break;
        case '+': slots[i]=slots[n.a]+slots[n.b];break;
        case '-': slots[i]=slots[n.a]-slots[n.b];break;
        case '*': slots[i]=slots[n.a]*slots[n.b];break;
        case '/': slots[i]=slots[n.a]/slots[n.b];break;
        case 'm': slots[i]=mn(slots[n.a],slots[n.b]);break;
        case 'M': slots[i]=maximum(slots[n.a],slots[n.b]);break;
        case 'n': slots[i]=opposite(slots[n.a]);break;
        case 's': slots[i]=sq(slots[n.a]);break;
        case 'p': slots[i]=pos(slots[n.a]);break;
        case 'r': slots[i]=rootOp(slots[n.a]);break;
        default: abort();
        }
    }
    return slots.at(p.root);
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    ifstream dags(argv[1]),input(argv[2]);
    if(!dags||!input)return 3;
    string name;
    size_t n,root;
    while(dags>>name>>n>>root){
        if(!n||root>=n)return 4;
        auto& pr=programs[name];
        pr.root=root;
        for(size_t i=0;i<n;i++){
            Node node;
            if(!(dags>>node.op>>node.a>>node.b))return 5;
            if(node.op=='c')node.constant=cn(node.a,node.b);
            pr.code.push_back(node);
        }
    }
    if(programs.size()!=40)return 6;
    I counts[4]={};
    I worst=INT64_MIN,delta=INT64_MIN,recordPass=0, checked=0;
    int branch;
    array<V,3> box{};
    I recorded;
    ofstream failures("dag-refine.txt");
    auto tic=chrono::steady_clock::now();
    while(input>>branch>>box[0].l>>box[0].h>>box[1].l>>box[1].h>>box[2].l>>box[2].h>>recorded){
        int variance=branch==0 ? int(box[1].h+box[2].h<=2*S) : (branch==1 ? 2 : 3);
        V a=ev(programs.at("A"),box), b=ev(programs.at("B"),box);
        int mode=a.l>=0&&b.l>=0 ? 1 : (a.h<=0&&b.h<=0 ? 2:0);
        const auto& base=programs.at("base_"+to_string(variance)+"_"+to_string(mode));
        array<D,3> vars{};
        array<V,3> center{};
        for(int j=0;j<3;j++){vars[j]=var(box[j],j);I m=box[j].l+(box[j].h-box[j].l)/2;center[j]=V(m,m);}
        D jet=ev(base,vars);
        V mid=ev(base,center);
        for(int j=0;j<3;j++)mid=mid+jet.d[j]*(box[j]-center[j]);
        I raw=min(mid.h,jet.v.h),bound=raw;
        int accepted=0;
        if(bound>-1099512){
            bound=raw-ev(programs.at("fallback"),box).l;
            accepted=1;
            if(bound>-1099512){
                V cap=ev(programs.at("cap"),box);
                I lower=INT64_MAX;
                constexpr I starts[]={0,S/256,S/128,S/64,S/32,S/16};
                for(int k=0;k<6;k++)if(starts[k]<=cap.h)
                    lower=min(lower,ev(programs.at("gain_"+to_string(variance)+"_"+to_string(k)),box).l);
                bound=raw-lower;
                accepted=2;
            }
        }
        if(bound>-1099512){accepted=3;failures<<checked<<" "<<bound<<" "<<recorded<<"\n";}
        counts[accepted]++;
        recordPass+=bound<=recorded;
        worst=max(worst,bound);
        delta=max(delta,bound-recorded);
        checked++;
    }
    cout<<"checked="<<checked<<" base="<<counts[0]<<" fallback="<<counts[1]<<" bin="<<counts[2]
        <<" require_refinement="<<counts[3]<<" max_selected_upper="<<worst
        <<" no_greater_than_record="<<recordPass<<" max_selected_minus_record="<<delta
        <<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<"\n";
    return 0;
}
