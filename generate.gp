\\ Optional search for witnesses. No output from this step is trusted.
default(parisizemax,192000000)
default(nbthreads,1)
setrand(1)
f=x^22+2*x^11-4;
B=bnfinit(f,1);
M=250000;
countp=0;
collectpr(p)={
  my(D=idealprimedec(B,p,if(p^2>M,1,0)),P,q,a,v);
  for(i=1,#D,
    P=D[i]; q=p^P.f; if(q>M,next);
    a=bnfisprincipal(B,P,3)[2];
    if(#a!=22||denominator(a)!=1||abs(nfeltnorm(B,a))!=q||idealhnf(B,a)!=idealhnf(B,P),error("generator ",P));
    v=Vecrev(lift(nfbasistoalg(B,4*a)),22);
    if(denominator(v)!=1,error("denominator"));
    write("primes.txt",[p,P.f,v]);
    countp++;
  )
}
{
  forprime(p=2,M,
    if(p<=500||kronecker(5,p)==1,collectpr(p));
  );
  print("witnesses ",countp);
  if(countp!=22164,error("census"));
}
quit
