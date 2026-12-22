/* recommended options for createNativeSolver; `sizes` is also what PE.coversPath needs. work ~ sandbox ms (phone is about 3-4x faster). */
(function(r){const S={
  flop:{ fast:{gamma:4,buckets:32,classes:4,turnBatch:7,batch:4,riverRaise:false,sizes:{flop:[0.33,0.75],turn:[0.66],river:[0.75]},work:11000,minIters:250,maxIters:1500,maxMB:350},
        brute:{gamma:4,buckets:48,classes:8,turnBatch:9,batch:4,riverRaise:false,sizes:{flop:[0.33,0.75,1.3],turn:[0.33,0.75,1.25],river:[0.75]},work:90000,minIters:400,maxIters:3000,maxMB:350} },
  turn:{ fast:{gamma:4,batch:12,sizes:{turn:[0.33,0.75,1.25],river:[0.5,1]},work:3200,minIters:300,maxIters:1500,maxMB:350},
        brute:{gamma:4,batch:24,sizes:{turn:[0.33,0.75,1.25],river:[0.33,0.75,1.3]},work:20000,minIters:500,maxIters:4000,maxMB:350} } };
r.NSOLVE=S; if(typeof module!=="undefined"&&module.exports)module.exports=S;})(typeof globalThis!=="undefined"?globalThis:self);
