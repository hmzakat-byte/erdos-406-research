import windows as w,sys,json
c,q=map(int,sys.argv[1:3])
h=(0,q,7,8,9,10,11)
k=45
P=[3**j-1 for j in h[1:]]
Q=[9**j-1 for j in h[1:]]
D=c*w.U%w.M
E=D*D*pow(2,-1,w.M)%w.M
nodes=[]
count=[0]*(k+1)
def rec(i,A,v):
    count[i]+=1
    if i==k:return -2
    p=3**i
    edges=[]
    for z in ((A,A+p) if i else (1,)):
        a=D*z//p%3
        vv=[u+a*b for u,b in zip(v,P)]
        signs={x%3 for x in vv}
        if 1 in signs and 2 in signs:continue
        nxt=rec(i+1,z,[(x+1)//3 for x in vv])
        if nxt!=-1:edges.append([E*z//p%3,nxt])
    if not edges:return -1
    nodes.append(edges)
    return len(nodes)-1
root=rec(0,0,[0]*6)
print(c,q,max(count),count[-1],len(nodes),flush=True)
with open('small%d%d.json'%(c,q),'w') as f:json.dump([P,Q,sorted(set(w.errors(h))),nodes,root,k],f)
