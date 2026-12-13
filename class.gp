\\ Verification only. Run in the directory containing primes.txt.
default(parisizemax,128000000)
default(nbthreads,1)
M=250000;
f=x^22+2*x^11-4;
sc=10^14;
\\ Integer bounds for sc*log(n), n>=1.
lpart(t)=sum(k=0,13,floor(2*sc*t^(2*k+1)/(2*k+1)));
l2=lpart(1/3);
ll(n)={my(e=logint(n,2)); e*l2+lpart((n-2^e)/(n+2^e))}
lh(n)=ll(n)+15*(1+logint(n,2));
\\ For odd p return the product of distinct factors of relevant degree.
eligible(p)={
  my(m=Mod(1,p)*f,d=logint(M,p),a=Mod(x,m),g=1,h);
  for(i=1,d,
    a=a^p;
    h=gcd(m,lift(a)-x);
    g=g*(h/gcd(h,g))
  );
  g/pollead(g)
}
check()={
  my(D=2^20*5^11*11^22,T=ll(M),R=readvec("primes.txt"),i=1,N=0,S=0,
     g,v,a,b,j,q,y,k,lo,hi,h,piup=31416/10000,lower,counts=vector(22));
  if(sum(k=1,100000,sc\k)-lh(100000)-sc/100000<sc*5772/10000,error("Euler"));
  forprime(p=2,M,
    if(p>2,g=eligible(p));
    while(i<=#R && R[i][1]==p,
      j=R[i][2]; v=R[i][3]; q=p^j;
      if(type(j)!="t_INT"||j<1||q>M||#v!=22||!isvec(v),error("input ",i));
      if(vecmin(vector(11,k,v[k]%4==0&&v[k+11]%2==0))!=1,error("integrality ",i));
      a=Polrev(v);
      if(abs(polresultant(f,a))!=4^22*q,error("norm ",i));
      if(p==2,
        if(i!=1||j!=2||a!=4*x,error("dyadic")),
        h=gcd(g,a*Mod(1,p));
        if(poldegree(h)!=j||!polisirreducible(h),error("membership ",i));
        g=g/h
      );
      lo=ll(q); hi=lh(q); y=q; k=1;
      while(y<=M,
        N++;
        S+=floor(lo*max(T-k*hi,0)/(T*(y+1)));
        y*=q; k++
      );
      counts[j]++; i++
    );
    if(if(p==2,i!=2,poldegree(g)!=0),error("missing prime over ",p))
  );
  if(i!=#R+1,error("extra entries"));
  lower=5772/10000+(ll(12566)-lh(1000))/sc+1/11-lh(D)/(22*sc)
       -(piup^2/4+2/11*lh(2)/sc)*sc/T+2/11*S/sc;
  print("primes ",#R," counts ",counts," powers ",N);
  print("floor sum ",S," lower bound rounded down ",floor(10^8*lower),"/10^8");
  if(#R!=22164||N!=22298||S!=470194229479345,error("count or sum"));
  if(lower!=11482500420424639307226982769/911475854435143800000000000000||lower<=1259/100000,error("bound"));
  print("CLASS OK")
}
isvec(v)=vecmin(vector(#v,j,type(v[j])=="t_INT"));
check()
quit
