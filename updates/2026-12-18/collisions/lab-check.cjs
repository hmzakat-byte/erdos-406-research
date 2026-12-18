const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const script=fs.readFileSync('lab.html','utf8').split('<script>')[1].split('</script>')[0];
const elements={};
const mock={getElementById(k){return elements[k]??={value:'12',addEventListener(e,fn){this[e]=fn},setAttribute(n,v){this[n]=v}}}};
const context={document:mock};vm.runInNewContext(script,context);
for(const n of [8,14,26,80,806,65536]){
 elements['p'+n].click();assert.equal(elements['p'+n]['aria-pressed'],'true');
}
for(let n=2;n<=2000;n++){
 const v=context.sample(n),s=v.str;
 assert(v.bound<=Math.min(...v.t));
 const words=Array.from({length:v.N},(_,i)=>s.slice(i,i+v.h)).sort();
 let c=0;
 for(let i=1,j=0;i<words.length;i++){if(words[i]!==words[i-1])j=i;c+=i-j}
 assert.equal(c,v.C);
 if(v.pair)assert.equal(new Set(v.pair.run).size,1);
}
for(const n of [2,8,26,80,806,2000,65536,100000]){
 elements.exp.value=String(n);elements.choose.submit({preventDefault(){}});
 const v=context.sample(n);
 for(let h=1;h<=Math.min(14,v.m);h++){
  elements.width.value=String(h);elements.width.input();
  const u=context.sample(n,h);
  assert(u.bound<=Math.min(...u.t));assert.equal(elements.reading.textContent,String(h));
  if(u.pair)assert.equal(new Set(u.pair.run).size,1);
 }
}
assert.equal(context.sample(65536).bound,9431);
assert.equal(context.sample(26).bound,0);
console.log('Calculator passed independent pair counts for exponents 2 through 2000, all presets and selected widths through exponent 100000.');
