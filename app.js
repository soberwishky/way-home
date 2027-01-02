'use strict';
const TFL='https://api.tfl.gov.uk', RDM='https://api1.raildata.org.uk/';
const RDM_PATHS=['1010-live-departure-board-dep1_2','1010-live-departure-board-dep'];
const PURLEY='1001229',HOME=[{ics:PURLEY,name:'Purley'},{ics:'1001538',name:'Upper Warlingham'},{ics:'1001072',name:'Coulsdon South'},{ics:'1001536',name:'Whyteleafe'}];
const ECR=[{ics:'1001089',name:'East Croydon'}],N=HOME.length;
const REFRESH=60000, MIN=60000;
const RAILMODES='national-rail,tube,overground,elizabeth-line,dlr,tram,walking';
const COL={bakerloo:'#b26300',central:'#dc241f',circle:'#ffc80a',district:'#007d32','hammersmith-city':'#f589a6',jubilee:'#838d93',metropolitan:'#9b0058',northern:'#000',piccadilly:'#0019a8',victoria:'#039be5','waterloo-city':'#76d0bd',elizabeth:'#60399e',dlr:'#00afad',tram:'#5fb526',liberty:'#5d6061',lioness:'#faa61a',mildmay:'#0077ad',suffragette:'#5bbd72',weaver:'#823a62',windrush:'#ed1b00',southern:'#3f9c35',thameslink:'#e9438d','gatwick-express':'#e2231a',southeastern:'#1d70b7','south-western-railway':'#24398c'};
const $=id=>document.getElementById(id);
const esc=s=>String(s??'').replace(/[&<>"']/g,c=>'&#'+c.charCodeAt(0)+';');
const store={get(k){try{return JSON.parse(localStorage.getItem(k))}catch{return null}},set(k,v){try{v==null?localStorage.removeItem(k):localStorage.setItem(k,JSON.stringify(v))}catch{}}};

/* Every time is London wall-clock time held as if it were UTC, so a phone in another time zone still shows UK times. */
const LON=new Intl.DateTimeFormat('en-GB',{timeZone:'Europe/London',year:'numeric',month:'2-digit',day:'2-digit',hour:'2-digit',minute:'2-digit',second:'2-digit',hourCycle:'h23'});
function london(d){const p={};for(const x of LON.formatToParts(d))p[x.type]=+x.value;return Date.UTC(p.year,p.month-1,p.day,p.hour,p.minute,p.second)}
const now=()=>london(new Date());
const local=s=>s?Date.parse(s.slice(0,19)+'Z'):null;
const zulu=s=>s?london(new Date(s)):null;
const hm=t=>new Date(t).toISOString().slice(11,16);
function near(str,ref){const m=/^(\d\d):?(\d\d)/.exec(str||'');if(!m)return null;let t=new Date(ref).setUTCHours(+m[1],+m[2],0,0);if(t-ref>432e5)t-=864e5;if(ref-t>432e5)t+=864e5;return t}

/* The app works both ways. Going out, the place typed in is the destination and each of the home stations is a start.
   Either way that place is kept in origin, and results are grouped by home station. */
let outbound=!!store.get('out');
let origin=store.get(outbound?'dest':'origin'), run=0, updated=0, last=0, loading=false, data=null, picks={}, keyBad=false;
let key=store.get('rdmKey')||'', avoid=!!store.get('avoid');

async function getJSON(url,opt={}){
  const c=new AbortController(), t=setTimeout(()=>c.abort(),20000);
  try{const r=await fetch(url,{...opt,signal:c.signal});
    if(!r.ok){const e=new Error('HTTP '+r.status);e.status=r.status;throw e}
    return await r.json()}finally{clearTimeout(t)}
}

/* ---------- When ---------- */
let when={mode:'now',t:0};
/* A chosen time that has gone by means now. */
function checkWhen(){if(when.mode!=='now'&&when.t<now()-MIN)when={mode:'now',t:0}}
/* Going out, the app is opened before setting off for the station, so the soonest train to suggest is 15 minutes away */
const AHEAD=15,ahead=()=>now()+(outbound?AHEAD*MIN:0),soon=()=>outbound?`Leave in ${AHEAD} mins`:'Leave now';
const timing=()=>when.mode==='now'?(outbound?{at:ahead()}:{}):{at:when.t,arrive:when.mode==='arrive'};
const start0=()=>when.mode==='leave'?Math.max(now(),when.t):ahead();
const far=t=>t-now()>120*MIN;

/* TfL's planner usually answers in 2 seconds but sometimes takes 25. If it is slow, ask again and use whichever comes first. */
async function planner(url){
  let done=false;const first=getJSON(url).finally(()=>done=true);first.catch(()=>{});
  await Promise.race([first.catch(()=>{}),new Promise(y=>setTimeout(y,3500))]);
  if(done)return first;
  try{return await Promise.any([first,getJSON(url+'&again=1')])}catch(e){throw e.errors?.[0]||e}
}

/* ---------- Routes (TfL journey planner) ---------- */
const clean=s=>String(s||'').replace(/\s+(Underground|Rail|DLR|Tram)?\s*(Station|Stop)$/i,'').replace(/^London (?=Victoria|Bridge Rail|Waterloo|Euston|St Pancras|Blackfriars|Paddington|Kings|Cannon|Charing|Liverpool|Marylebone|Fenchurch)/,'').replace(' International LL','').replace(/ \(London\)$/,'').trim();
/* 1 if any stop is in Zone 1. That is what makes TfL charge the higher fare. */
const zoneOf=ids=>ids.some(x=>ZONE1.has(x))?1:0;
const worst=legs=>Math.max(0,...legs.map(l=>l.zone));
/* Prefer train only: no Tube, DLR or tram when a train station is a reasonable walk away */
let trains=!!store.get('trains');
const TRAINMODES='national-rail,overground,elizabeth-line,walking',FIRSTWALK=20,MIDWALK=12;
const noTube=j=>j.legs.every(l=>/^(walking|national-rail|overground|elizabeth-line|replacement-bus)$/.test(l.mode));
const walkable=j=>j.legs.every((l,i,x)=>l.mode!=='walking'||l.mins<=(i===0||i===x.length-1?FIRSTWALK:MIDWALK));
const spot=()=>origin.lat.toFixed(5)+','+origin.lon.toFixed(5);
const starts={};
/* How to begin by train, or going out, how to end: from the station itself, on foot from its position (Leicester Square to Charing Cross), or not at all.
   The first search finds out and the others wait for it. */
function trainStart(k,get){
  return starts[k]||=(async()=>{
    for(const from of origin.ics?[origin.ics,spot()]:[spot()]){const js=await get(from);if(js.length)return{from,js}}
    return{};
  })().catch(e=>{delete starts[k];throw e});
}
async function journeys(dest,o={}){
  if(!trains||o.any)return routes(dest,o);
  if(dest.place){
    const get=(to,x=o)=>routes({...dest,to},{...x,modes:TRAINMODES}).then(js=>js.filter(j=>noTube(j)&&walkable(j)));
    const s=await trainStart('to'+(origin.ics||spot()),to=>get(to,{...o,via:''}));
    const js=s.from?await get(s.from):[];
    return js.length?js:routes(dest,o);
  }
  const get=(from,x=o)=>routes(dest,{...x,from,modes:TRAINMODES}).then(js=>js.filter(j=>noTube(j)&&walkable(j)));
  let from=o.from,js=[];
  if(!from){
    const k=origin.ics||spot(),mine=!starts[k],s=await trainStart(k,f=>get(f,{...o,via:''}));
    from=s.from;if(mine&&from&&!o.via)return s.js;
  }
  if(from)js=await get(from);
  return js.length?js:routes(dest,o);
}
/* Walking from one of the stations to another is not a way of getting there by train */
const isHome=ics=>HOME.some(h=>h.ics===ics);
const between=l=>l?.mode==='walking'&&l.fromIcs!==l.toIcs&&isHome(l.fromIcs)&&isHome(l.toIcs);
const hike=(legs,ics)=>{if(outbound)return between(legs[0])||between(legs.at(-1));const l=legs.at(-1);return l?.mode==='walking'&&l.fromIcs!==ics&&isHome(l.fromIcs)};
const WHYTELEAFE='1001536';
/* TfL offers a walk from Upper Warlingham in place of later trains to or from Whyteleafe, so when it does, ask for the trains, which all go through Purley */
async function routes(dest,o={}){
  const js=await ask(dest,o),ok=js.filter(j=>!hike(j.legs,dest.ics));
  if(ok.length===js.length||o.via||(dest.ics!==WHYTELEAFE&&o.from!==WHYTELEAFE))return ok;
  const key=j=>j.legs.map(l=>l.line+l.sdep+l.toIcs).join(),have=new Set(ok.map(key));
  const more=await ask(dest,{...o,via:PURLEY}).catch(e=>{if(ok.length)return[];throw e});
  return[...ok,...more.filter(j=>!hike(j.legs,dest.ics)&&!have.has(key(j)))];
}
async function ask(dest,{via='',from=origin.ics||spot(),at=0,arrive=false,modes=RAILMODES}={}){
  const u=`${TFL}/Journey/JourneyResults/${encodeURIComponent(from)}/to/${encodeURIComponent(dest.to||dest.ics||spot())}?journeyPreference=LeastTime${via?'&via='+via:''}${at?`&timeIs=${arrive?'Arriving':'Departing'}&date=${new Date(at).toISOString().slice(0,10).replace(/-/g,'')}&time=${hm(at).replace(':','')}`:''}`;
  let r;
  try{r=await planner(u+'&mode='+modes)}catch(e){if(e.status!==404)throw e;r={}}
  if(!r.journeys?.length&&!via&&modes===RAILMODES)try{r=await planner(u)}catch(e){if(e.status!==404)throw e;r={}}  // allow a bus when no station is within walking distance
  const js=learn((r.journeys||[]).map(j=>({legs:j.legs.map((l,i,all)=>{
    const o=l.routeOptions?.[0]||{};
    return {mode:l.mode.id,line:o.lineIdentifier?.id||'',lineName:o.name||l.mode.name,toward:clean(o.directions?.[0]),
      fromIcs:l.departurePoint.icsCode,toIcs:l.arrivalPoint.icsCode,lat:l.departurePoint.lat,lon:l.departurePoint.lon,toLat:l.arrivalPoint.lat,toLon:l.arrivalPoint.lon,fromId:l.departurePoint.naptanId||'',toId:l.arrivalPoint.naptanId||'',from:clean(l.departurePoint.commonName),to:clean(l.arrivalPoint.commonName),
      sdep:local(l.scheduledDepartureTime||l.departureTime),dep:local(l.departureTime),arr:local(l.arrivalTime),mins:l.duration,change:+l.interChangeDuration||0,changeTo:all[i+1]?.departurePoint.naptanId||'',
      zone:/walking|bus/.test(l.mode.id)?0:zoneOf([l.departurePoint.naptanId,l.arrivalPoint.naptanId,...(l.path?.stopPoints||[]).map(s=>s.id)])};
  }).filter(l=>!(l.mode==='walking'&&l.mins<1))})).filter(j=>j.legs.length));
  // TfL names a typed address by its nearest house, so use the name that was chosen
  if(dest.place)for(const j of js){const l=j.legs.at(-1);if(!ride(l)&&(!l.toIcs||dest.to===spot()))l.to=origin.name}
  return js;
}

/* ---------- Live boards, each fetched once per refresh ---------- */
let cache=new Map();
const once=(k,f)=>{if(!cache.has(k))cache.set(k,f().catch(()=>null));return cache.get(k)};
const plat=s=>{const m=/platform\s+([\w]+)/i.exec(s||'');const p=m?m[1]:/^\w{1,3}$/.test(s||'')?s:'';return /^unknown$/i.test(p)?'':p.toUpperCase()};

/* Which end stations a train can show and still call at our stop. Line maps barely change, so keep them for a week. */
const seqs={};
async function towards(line,a,b){
  const k='seq2:'+line;
  seqs[k]??=(async()=>{const c=store.get(k);if(c&&Date.now()-c.t<6048e5)return c.r;
    const r=(await Promise.all(['inbound','outbound'].map(d=>getJSON(`${TFL}/Line/${line}/Route/Sequence/${d}?excludeCrowding=true`)))).flatMap(s=>(s.orderedLineRoutes||[]).map(x=>x.naptanIds));
    store.set(k,{t:Date.now(),r});return r})().catch(()=>{delete seqs[k];return []});
  const ok=new Set();for(const r of await seqs[k]){const i=r.indexOf(a),j=r.indexOf(b,i+1);if(i>=0&&j>i)r.slice(j).forEach(x=>ok.add(x))}
  return ok;
}
async function metroLive(l){
  const [rows,ok]=await Promise.all([once('arr:'+l.fromId,()=>getJSON(`${TFL}/StopPoint/${l.fromId}/Arrivals`)),towards(l.line,l.fromId,l.toId)]);
  const c=(rows||[]).filter(a=>a.lineId===l.line&&a.destinationNaptanId!==l.fromId&&(ok.has(a.destinationNaptanId)||(l.toward&&clean(a.destinationName)===l.toward)))
    .map(a=>({t:zulu(a.expectedArrival),p:plat(a.platformName)})).sort((x,y)=>x.t-y.t);
  const hit=c.find(a=>a.t>=l.dep-30000&&a.t<l.dep+15*MIN), ps=new Set(c.map(a=>a.p).filter(Boolean));
  l.platform=hit?.p||(ps.size===1?[...ps][0]:'');
  if(hit){l.live=true;l.next=hit.t}
}
async function tflTimedLive(l){
  if(far(l.sdep))return;
  const [rows,ok]=await Promise.all([once('ad:'+l.fromId+l.line,()=>getJSON(`${TFL}/StopPoint/${l.fromId}/ArrivalDepartures?lineIds=${l.line}`)),
    l.mode==='national-rail'?null:towards(l.line,l.fromId,l.toId)]);
  if(!Array.isArray(rows))return;
  const same=rows.filter(r=>Math.abs(zulu(r.scheduledTimeOfDeparture)-l.sdep)<MIN);
  const h=same.find(r=>clean(r.destinationName)===l.toward)||(ok&&same.find(r=>ok.has(r.destinationNaptanId)));
  if(!h){ // same line and direction normally uses one platform
    const ps=new Set(rows.filter(r=>clean(r.destinationName)===l.toward||ok?.has(r.destinationNaptanId)).map(r=>plat(r.platformName)).filter(Boolean));
    if(l.mode!=='national-rail'&&ps.size===1)l.platform=[...ps][0];
    return}
  l.live=true;l.platform=plat(h.platformName);
  if(h.departureStatus==='Cancelled')l.cancelled=true;
  else if(h.estimatedTimeOfDeparture)shift(l,zulu(h.estimatedTimeOfDeparture));
  else if(h.departureStatus==='Delayed'){if(l.sdep>=now()-MIN)l.unknownDelay=true}
}
const shift=(l,t)=>{const d=t-l.sdep;l.arr=l.arr-l.dep+l.sdep+d;l.dep=t};

async function rdm(path,k=key){
  let err;
  const saved=store.get('rdmPath');
  for(const p of [...new Set([saved,...RDM_PATHS].filter(x=>RDM_PATHS.includes(x)))]){
    try{const r=await getJSON(`${RDM}${p}/LDBWS/api/20220120/${path}`,{headers:{'x-apikey':k}});if(p!==saved)store.set('rdmPath',p);return r}
    catch(e){err=e;if(e.status!==401&&e.status!==403)throw e}
  }
  throw err;
}
/* A train that splits has two lists of stops, the second starting where it divides. No feed says which part is the front,
   but both stand at one platform, so the part that leaves first must be. Worked out once per train, and left open if the times do not settle it. */
const fronts={};
async function frontPart(at,ends,t,from){
  const k=[at,...ends,t].join();if(k in fronts)return fronts[k];
  const off=Math.min(119,Math.max(0,Math.floor((t-now())/(30*MIN))*30)),b=await Promise.all(ends.map(e=>once(`rdm:${at}${e}${off}`,()=>rdm(`GetDepBoardWithDetails/${at}?numRows=10&filterCrs=${e}&filterType=to&timeOffset=${off}&timeWindow=60`))));
  const [p,q]=b.map((x,i)=>(x?.trainServices||[]).filter(s=>s.destination?.length===1&&s.destination[0].crs===ends[i]&&s.origin?.[0]?.crs===from).map(s=>({t:near(s.std,t),p:s.platform})).filter(s=>s.t>=t-MIN&&s.t<=t+20*MIN).sort((x,y)=>x.t-y.t)[0]);
  if(!p||!q||p.t===q.t||(p.p&&q.p&&p.p!==q.p))return null;
  return fronts[k]=p.t<q.t?0:1;
}
async function portion(l,s,b){
  const G=(s.subsequentCallingPoints||[]).map(g=>g.callingPoint||[]);if(G.length!==2||!G[1].length)return;
  const at=G[1][0],cut=G[0].findIndex(c=>c.crs===at.crs);if(cut<0)return;
  const [x,y]=[G[0].slice(cut+1),G[1].slice(1)].map(g=>g.some(c=>c.crs===b));if(x===y)return;  // getting off before the split, or both parts call there
  const mine=x?0:1,front=G[0][cut].detachFront?1:await frontPart(at.crs,G.map(g=>g.at(-1).crs),near(at.st,l.sdep),s.origin?.[0]?.crs).catch(()=>null);
  l.part={at:clean(at.locationName),end:clean(G[mine].at(-1).locationName),n:+(mine?at:G[0][cut]).length||0,where:front===null?'':front===mine?'front':'rear'};
  if(mine&&s.subsequentCallingPoints[1].assocIsCancelled)l.cancelled=true;
}
async function railLive(l){
  const a=CRS[l.fromId.slice(4)], b=CRS[l.toId.slice(4)];
  if(key&&!keyBad&&a&&b&&l.sdep-now()<150*MIN){
    const off=Math.min(119,Math.max(0,Math.floor((l.sdep-now())/(30*MIN))*30));
    const r=await once(`rdm:${a}${b}${off}`,()=>rdm(`GetDepBoardWithDetails/${a}?numRows=10&filterCrs=${b}&filterType=to&timeOffset=${off}&timeWindow=35`).catch(e=>{if(e.status===401||e.status===403)keyBad=true;throw e}));
    const same=(r?.trainServices||[]).filter(s=>near(s.std,l.sdep)===l.sdep);
    const s=same.find(s=>(s.destination||[]).some(d=>clean(d.locationName)===l.toward))||(same.length===1?same[0]:null);
    if(s){
      l.live=true;l.platform=s.platform||'';l.toward=words((s.destination||[]).map(d=>clean(d.locationName)).filter(Boolean))||l.toward;l.reason=(s.cancelReason||s.delayReason||'').replace(/^This (?:service|train) (?:has been|was|is being) (?:delayed|cancelled) (?:by|because of|due to) (?:an? )?(.)/i,(m,c)=>c.toUpperCase());
      if(s.isCancelled||/cancel/i.test(s.etd)){l.cancelled=true;return}
      const ec=b!=='ECR'&&(s.subsequentCallingPoints||[]).flatMap(g=>g.callingPoint||[]).find(c=>c.crs==='ECR');
      if(ec&&!/cancel/i.test(ec.et)){const st=near(ec.st,l.sdep);l.ecr={st,t:near(ec.et,l.sdep)||st}}
      const cp=(s.subsequentCallingPoints||[]).flatMap(g=>g.callingPoint||[]).find(c=>c.crs===b);
      if(cp&&/cancel/i.test(cp.et)){l.cancelled=true;return}
      await portion(l,s,b);if(l.cancelled)return;
      const etd=near(s.etd,l.sdep);if(etd)shift(l,etd);else if(/delay/i.test(s.etd))l.unknownDelay=true;
      const eta=cp&&(near(cp.et,l.sdep)||(/on time/i.test(cp.et)?near(cp.st,l.sdep):null));if(eta)l.arr=eta;
      return;
    }
  }
  if(l.line==='thameslink')await tflTimedLive(l);
}
async function enrich(j){
  j.plan=j.legs;j.legs=j.plan.map(l=>({...l}));  // plan stays as TfL gave it, legs take live changes
  await Promise.all(j.legs.map(async l=>{try{
    if(l.mode==='national-rail')await railLive(l);
    else if(l.mode==='elizabeth-line'||l.mode==='overground')await tflTimedLive(l);
    else if(['tube','dlr','tram'].includes(l.mode))await metroLive(l);
  }catch{}}));
  // Carry delays forward and spot connections that no longer work
  let t=null;
  for(const l of j.legs){
    if(t!=null&&l.dep<t){
      if(['national-rail','elizabeth-line','overground','replacement-bus','bus'].includes(l.mode))l.missed=true;
      else{const d=t-l.dep;l.dep+=d;l.arr+=d;if(l.next<l.dep)l.next=null}
    }
    t=l.arr;
  }
  j.dep=j.legs[0].dep;j.arr=t;
  j.zone=worst(j.legs);
  j.bad=j.legs.some(l=>l.cancelled||l.missed);
  j.id=j.legs.filter(l=>l.mode!=='walking').map(l=>l.line+l.sdep+l.toId).join('|')||'walk';
  return j;
}
const rank=(a,b)=>(a.bad-b.bad)||(avoid&&a.zone-b.zone)||(a.arr-b.arr)||(b.dep-a.dep);
/* TfL cannot avoid zones, so ask it to go through outer interchanges and keep what stays out of Zone 1.
   The first look tries each one; later refreshes only repeat those that worked, to stay within TfL's request limit. */
const VIA={streatham:'51.4258,-0.1317',norwood:'51.3970,-0.0752',beckenham:'51.4110,-0.0259',richmond:'51.4631,-0.3013',brompton:'51.4872,-0.1953',canada:'51.4982,-0.0502'};
function gateways(lat,lon){
  if(lon<-.17)return lat>=51.45?[VIA.richmond,VIA.brompton]:[VIA.streatham];
  if(lat>51.5)return[VIA.canada,VIA.brompton];
  return lon<-.07?[VIA.streatham,VIA.norwood]:[VIA.beckenham,VIA.norwood];
}
const DAY=new Date().toISOString().slice(0,10),useful=(u=>u?.day===DAY?u.v:{})(store.get('useful'));
/* Plainly inside Zone 1, where no route can avoid it */
const central=(lat,lon)=>lat>51.4945&&lat<51.528&&lon>-.18&&lon<-.08;
async function around(dest,start={},part){
  const lat=start.lat??origin.lat,lon=start.lon??origin.lon,k=[lat.toFixed(2),lon.toFixed(2),dest.place?'from'+start.from:dest.ics,trains].join();
  const src=useful[k]||(central(lat,lon)?['']:['',...gateways(lat,lon)]);
  const rs=await Promise.allSettled(src.map(via=>journeys(dest,{...start,via}).then(js=>{const ok=js.filter(j=>!worst(j.legs));if(part&&ok.length)part(ok);return js})));
  if(rs.every(r=>r.status==='rejected'))throw rs[0].reason;
  const all=rs.flatMap(r=>r.value||[]);if(!all.length)return all;
  const best=Math.min(...all.map(j=>worst(j.legs)));
  if(rs.every(r=>r.status==='fulfilled'))useful[k]=best?['']:src.filter((v,i)=>rs[i].value.some(j=>worst(j.legs)===best));
  store.set('useful',{day:DAY,v:useful});
  return all.filter(j=>worst(j.legs)===best);
}
/* Journeys the person built by changing a train. Kept through refreshes until they arrive. */
const customs={};
for(const[k,v]of Object.entries(store.get('customs')||{}))if(v.plans&&Object.values(v.plans).some(p=>p.at(-1).arr>now()-5*MIN))customs[k]={plans:v.plans};
async function keepCustom(k){
  const c=customs[k];if(!c)return;
  for(const ics in c.plans)if(hike(c.plans[ics],ics))delete c.plans[ics];
  if(!Object.keys(c.plans).length){delete customs[k];saveCustoms();return}
  const by=Object.fromEntries(await Promise.all(Object.entries(c.plans).map(async([ics,p])=>[ics,await enrich({legs:p.map(l=>({...l}))})])));
  if(customs[k]!==c)return;
  if(Object.values(by).every(j=>j.arr<now()-5*MIN)){delete customs[k];saveCustoms()}else c.g=unit(by,'own');
}
const tidy=js=>{const seen=new Set();return js.sort(rank).filter(j=>!seen.has(j.id)&&seen.add(j.id)).slice(0,8)};
/* Routes between a home station and the place typed in, in the direction chosen */
const plan=(ics,o)=>{const d=outbound?{ics:origin.ics,place:true}:{ics};return avoid?around(d,outbound?{...o,lat:origin.lat,lon:origin.lon}:o,o.part):journeys(d,o)};
/* part is called with early results, before every source has answered */
async function load(dest,part){
  if(origin.ics===dest.ics)return{dest,here:true};
  let early=[];
  const some=part&&(async js=>{early=tidy([...early,...await Promise.all(js.map(j=>enrich({legs:j.legs.map(l=>({...l}))})))]);part({dest,js:early,wait:true})});
  const js=await plan(dest.ics,{...timing(),...(outbound?{from:dest.ics}:{}),part:some});
  const got=await Promise.all(js.map(enrich));
  return{dest,js:tidy(got),lost:await lost(got).catch(()=>[])};
}
/* Cancelled trains, with the times the trip would have had. Some come from TfL's own routes. National Rail's board adds
   any other cancelled train on the same first stretch, joined to the same onward trains. */
async function lost(js){
  const out=[],add=(l,legs)=>{if(fits({legs}))out.push({k:train(l),l:{...plain(l),dep:l.sdep},dep:legs[0].dep,arr:legs.at(-1).arr,zone:worst(legs),tube:!noTube({legs})})};
  for(const j of js){const i=j.legs.findIndex(l=>l.cancelled);if(i>=0)add(j.plan[i],j.plan)}
  if(key&&!keyBad&&start0()-now()<115*MIN){
    const off=Math.max(0,Math.floor((start0()-now())/(30*MIN))*30),seen=new Set();
    await Promise.all(js.map(async j=>{
      const i=j.plan.findIndex(ride),l=j.plan[i];if(l?.mode!=='national-rail')return;
      const a=CRS[l.fromId.slice(4)],b=CRS[l.toId.slice(4)],k=a+b;if(!a||!b||seen.has(k))return;seen.add(k);
      const r=await once(`rdm:${k}${off}`,()=>rdm(`GetDepBoardWithDetails/${a}?numRows=10&filterCrs=${b}&filterType=to&timeOffset=${off}&timeWindow=35`));
      for(const s of r?.trainServices||[]){
        const cp=(s.subsequentCallingPoints||[]).flatMap(g=>g.callingPoint||[]).find(c=>c.crs===b),sdep=near(s.std,now()),arr=near(cp?.st,sdep);
        if(!sdep||!arr||!(s.isCancelled||/cancel/i.test(s.etd)||/cancel/i.test(cp.et)))continue;
        const x={...plain(l),sdep,dep:sdep,arr,line:s.operator.toLowerCase().replace(/ /g,'-'),lineName:s.operator,toward:words((s.destination||[]).map(d=>clean(d.locationName)).filter(Boolean))||l.toward};
        const first=join(j.plan.slice(0,i),[x]),rest=j.plan.slice(i+1),ends=[];
        if(!rest.some(ride)){let t=arr;ends.push([...first,...rest.map(w=>{const d=w.arr-w.dep;w={...w,dep:t,arr:t+d};t+=d;return w})])}
        else for(const o of js)ends.push(...via2(made(first,first),o,0).map(v=>v.legs));
        const best=ends.filter(e=>fits({legs:e})).sort((p,q)=>p.at(-1).arr-q.at(-1).arr)[0];if(best)add(x,best);
      }
    }));
  }
  return out;
}

/* ---------- Refresh ---------- */
/* TfL's planner drops a route when a change is shorter than its fixed allowance, even if it is easily made.
   So take the first station's own departures and join them to the next trains, using the same rule as everywhere else. */
async function sooner(ds){
  if(when.mode==='arrive')return;
  const js=ds.filter(d=>d.dest.ics!==PURLEY).slice(0,N-1).flatMap(d=>d.js||[]).filter(j=>!j.bad&&j.legs.filter(ride).length>1).sort((a,b)=>a.arr-b.arr),j=js[0];if(!j)return;
  const i=j.legs.findIndex(ride),l=j.legs[i],before=j.plan.slice(0,i),ready=start0()+before.reduce((n,x)=>n+x.arr-x.dep,0);
  const have=new Set(js.map(x=>train(x.legs.find(ride))));
  const found=(await direct(l,ready)).filter(t=>t.etd>=ready&&!have.has(train(t))).sort((a,b)=>a.sdep-b.sdep).slice(0,6);if(!found.length)return;
  const at=Math.ceil(Math.min(...found.map(t=>t.arr+t.etd-t.sdep))/MIN+3)*MIN;
  await Promise.all(ds.map(async d=>{
    if(d.here||!d.js||d.dest.ics===l.toIcs)return;
    const on=(await journeys(d.dest,{from:l.toIcs,at}).catch(()=>[])).sort((a,b)=>a.legs.at(-1).arr-b.legs.at(-1).arr),zone=Math.min(1,...d.js.map(x=>x.zone));
    const add=found.map(t=>{
      const got=t.arr+t.etd-t.sdep,x=on.find(o=>{const f=o.legs[0];return f.dep>=got+(ride(f)?minChange(t,f):0)*MIN});
      return x&&enrich({legs:join(before,[plain(t),...x.legs])});
    }).filter(Boolean);
    d.js=tidy([...d.js,...(await Promise.all(add)).filter(x=>!x.bad&&(!avoid||x.zone<=zone))]);
  }));
}
/* Nearly every route runs through East Croydon, so its next trains to each station fill in choices TfL leaves out. */
async function onward(js){
  const ok=(js||[]).filter(j=>!j.bad&&j.arr>now());if(!ok.length||origin.ics===ECR[0].ics)return[];
  const o=when.mode==='arrive'?timing():{at:Math.ceil(Math.min(...ok.map(j=>j.arr))/MIN+3)*MIN};
  return(await Promise.all(HOME.map(async d=>{try{return(await Promise.all((await journeys(d,{from:ECR[0].ics,...o})).map(enrich))).map(j=>({j,ics:d.ics}))}catch{return[]}}))).flat();
}
const setup=()=>['4',outbound,origin.ics||(origin.gps?'gps':origin.lat+','+origin.lon),avoid,trains,quick,when.mode,when.t].join('|');
async function refresh(){
  if(!origin)return;
  const me=++run;loading=true;last=Date.now();checkWhen();showWhen();document.body.classList.add('busy');stamp();
  if(origin.gps){
    try{const p=await position(30000);if(me!==run)return;const o=gpsOrigin(p);if(o)origin=o;else if(!data){loading=false;document.body.classList.remove('busy');say('You appear to be outside London. Enter a London starting point.');stamp();return}}catch{}
  }
  cache=new Map();
  const all=outbound?HOME:[...HOME,...ECR],old=data&&!data.partial?data:null;
  // With nothing on screen, show each answer as it lands. Otherwise keep the old results until the new ones are complete.
  const live=old?null:all.map(dest=>({dest,js:[],wait:true}));
  const paint=()=>{if(live&&me===run&&live.some(d=>d.js?.length)){data=live;data.partial=true;render()}};
  let next=[];
  const res=await Promise.allSettled(all.map(async(dest,i)=>{
    const d=await load(dest,live&&(p=>{if(me===run&&live[i].wait){live[i]=p;paint()}}));
    if(live){live[i]=d;paint()}
    if(i===N&&!d.here)next=await onward(d.js);
    return d;
  }));
  if(me!==run)return;
  if(!outbound)await sooner(res.filter(x=>x.status==='fulfilled').map(x=>x.value)).catch(()=>{});if(me!==run)return;
  await Promise.all(Object.keys(customs).map(k=>keepCustom(k).catch(()=>{})));if(me!==run)return;
  loading=false;document.body.classList.remove('busy');
  const failed=res.filter(r=>r.status==='rejected');
  data=res.map((r,i)=>r.status==='fulfilled'?r.value:(old?.[i]?.js?{...old[i],stale:true}:{dest:all[i],err:true}));
  data.next=next;
  if(failed.length<res.length)updated=Date.now();
  if(!failed.length)store.set('last',{setup:setup(),t:updated,data:[...data],next});
  say(failed.length?(failed.some(f=>f.reason?.status===429)?'TfL is limiting requests. Trying again within a minute.':navigator.onLine===false?'You are offline. Times may be out of date.':'Some routes did not load. Trying again within a minute.'):keyBad?'National Rail rejected your key. Check it in settings.':'');
  render();stamp();
  await loadFare();if(me===run)render();
}
/* Reopening within 15 minutes shows the last results at once while new ones load. */
function recall(){
  const l=store.get('last');if(!l||!origin||l.setup!==setup()||Date.now()-l.t>9e5)return;
  data=l.data;data.next=l.next||[];updated=l.t;
}
function say(t){$('msg').textContent=t;$('msg').hidden=!t}
function stamp(){
  $('stamp').innerHTML=!origin?'':loading?'Updating':updated?`<span class="long">Updated </span>${hm(london(new Date(updated)))}`:'';
  $('refresh').hidden=!origin;
}
setInterval(()=>{if(!document.hidden&&origin&&Date.now()-last>=REFRESH)refresh()},1000);
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&origin&&Date.now()-last>15000)refresh()});
addEventListener('online',()=>refresh());

/* ---------- Which train to take ----------
   Journeys are grouped by their first train. A group knows the best arrival at each destination after taking it,
   including by joining a later journey part way, so one first train can be compared across all destinations. */
const ride=l=>l.mode!=='walking', timed=l=>['national-rail','elizabeth-line','overground'].includes(l.mode);
const train=l=>l.line+Math.floor((timed(l)?l.sdep:l.dep)/MIN)+(l.fromIcs||l.from);
const same=(a,b)=>ride(a)?ride(b)&&train(a)===train(b):!ride(b)&&a.toIcs===b.toIcs;
/* ---------- Changing trains ----------
   TfL allows a fixed number of minutes at each station. These are a start; the rest are learned from its answers.
   Normally a change may be up to 3 minutes under that. With tighter connections on, 3 minutes is enough anywhere. */
let quick=!!store.get('quick');
const often=l=>['tube','dlr','tram'].includes(l.mode),kind=l=>often(l)?'m':'r';
const allow={r1000139:10,m1000139:8,m1000248:10,r1001089:5,r1001229:4,...store.get('allow')};
function learn(js){
  let hit=false;
  for(const j of js)j.legs.forEach((l,i)=>{const n=j.legs[i+1],k=kind(l)+l.toIcs;if(l.change&&n&&ride(l)&&ride(n)&&!((allow[k]||0)>=l.change)){allow[k]=l.change;hit=true}});
  if(hit)store.set('allow',allow);
  return js;
}
function allowance(p,n){
  if(!p||!ride(p)||!ride(n)||n.stay)return 0;
  if(p.change&&p.changeTo&&p.changeTo===n.fromId)return p.change;
  return p.toIcs===n.fromIcs&&allow[kind(p)+p.toIcs]||0;
}
const minChange=(p,n)=>quick?3:Math.max(3,allowance(p,n)-3);
/* True if every change from leg i on is long enough. Tube, DLR and tram run often enough that missing one hardly matters. */
const fits=(j,i=0)=>j.legs.every((n,k,L)=>{const p=L[k-1];return!p||k<i||!ride(p)||!ride(n)||n.stay||often(n)||Math.round((n.dep-p.arr)/MIN)>=minChange(p,n)});
const minutes=n=>n+(n===1?' min':' mins');
const firstRide=j=>j.legs.find(ride)||j.legs[0];
function made(legs,plan){return{legs,plan,dep:legs[0].dep,arr:legs.at(-1).arr,zone:worst(legs),bad:legs.some(l=>l.cancelled||l.missed)}}
const shared=(a,b)=>{let n=0;while(a.legs[n]&&b.legs[n]&&same(a.legs[n],b.legs[n]))n++;return n};
const better=(a,b,base)=>!b||(a.bad-b.bad||Math.floor(a.arr/MIN)-Math.floor(b.arr/MIN)||a.legs.filter(ride).length-b.legs.filter(ride).length||(base?shared(b,base)-shared(a,base):0)||a.legs.length-b.legs.length)<0;
/* Follow p, then join j at a station both use. Any train that calls at East Croydon can be left there. */
function via2(p,j,start,from=0){
  const out=[];if(j.bad)return out;
  for(let a=p.legs.findIndex(ride);a>=0&&a<p.legs.length;a++){
    const x=p.legs[a],y=p.plan[a];if(x.cancelled||x.missed)break;if(a<from)continue;
    const stop={to:'East Croydon',toIcs:ECR[0].ics,toId:'910GECROYDN',toLat:51.3757,toLon:-.0927,part:null};
    for(const[l,m]of[[x,y],...(x.ecr&&x.toIcs!==stop.toIcs&&x.ecr.t<x.arr?[[{...x,...stop,arr:x.ecr.t},{...y,...stop,arr:x.ecr.st}]]:[])]){
      const q=j.legs.findIndex((n,i)=>i>=start&&n.fromIcs===l.toIcs&&n.dep>=l.arr+(ride(n)&&ride(l)?minChange(l,n)*MIN:0));
      if(q>=start)out.push(made([...p.legs.slice(0,a),l,...j.legs.slice(q).map(n=>({...n,missed:false}))],[...p.plan.slice(0,a),m,...j.plan.slice(q)]));
    }
  }
  return out;
}
/* A journey that changes at Purley on the way to another station also gets you to Purley */
function purley({j,ics}){
  const n=ics===PURLEY?0:j.legs.findIndex(l=>l.toIcs===PURLEY)+1;if(!n||n===j.legs.length)return[];
  return[{j:made(j.legs.slice(0,n),j.plan.slice(0,n)),ics:PURLEY}];
}
function group(ds,extra=[],next=[]){
  let all=ds.flatMap(d=>(d.js||[]).map(j=>({j,ics:d.dest.ics})));
  if(!outbound&&ds.some(d=>d.dest.ics===PURLEY&&!d.here)){all=[...all,...all.flatMap(purley)];next=[...next,...next.flatMap(purley)]}
  if(trains){const ok=new Set([...all,...(all.some(x=>noTube(x.j))?next:[])].filter(x=>noTube(x.j)).map(x=>x.ics));all=all.filter(x=>noTube(x.j)||!ok.has(x.ics))}
  const strict=new Set(all.filter(x=>fits(x.j)).map(x=>x.ics)),gs=new Map(),via=new Set(next.map(x=>x.j));
  all=all.filter(x=>fits(x.j)||!strict.has(x.ics));extra=extra.filter(j=>fits(j));next=next.filter(x=>fits(x.j));
  for(const j of[...all.map(x=>x.j),...extra]){const k=train(firstRide(j));if(!gs.has(k))gs.set(k,[]);gs.get(k).push(j)}
  const out=[];
  for(const[k,js]of gs){
    const own=js.filter(j=>!extra.includes(j)),base=(own.length?own:js).reduce((a,b)=>better(b,a)?b:a),by={};
    for(const{j,ics}of[...all,...next]){
      const tries=js.includes(j)?[j]:[],start=via.has(j)?0:1;
      for(const p of js)tries.push(...via2(p,j,start));
      for(const t of tries)if((fits(t)||!strict.has(ics))&&better(t,by[ics],base))by[ics]=t;
    }
    if(Object.keys(by).length)out.push(unit(by,k));
  }
  // Drop a first train if a later one gets everywhere just as soon
  const late0=when.mode==='arrive'?when.t+MIN/2:Infinity;
  const live=out.map(g=>{const ok=g.list.filter(x=>x.j.arr<=late0);return ok.length===g.list.length?g:ok.length?unit(Object.fromEntries(ok.map(x=>[x.ics,x.j])),g.k):null}).filter(g=>g&&g.dep>=start0()-1.5*MIN),at=(g,i)=>g.by[i]?g.by[i].arr+(g.by[i].bad?864e5:0):Infinity;
  const ids=ds.map(d=>d.dest.ics);
  const keep=live.filter(g=>!live.some(o=>o!==g&&(o.dep>g.dep||(o.dep===g.dep&&o.k<g.k))&&ids.every(i=>Math.floor(at(o,i)/MIN)<=Math.floor(at(g,i)/MIN))));
  // The best first train for each station: soonest there, or when arriving by a time, the last one that makes it
  keep.best={};
  for(const i of ids){
    const c=keep.filter(g=>g.by[i]&&!g.by[i].bad);if(!c.length)continue;const m=Math.min(...c.map(g=>Math.floor(at(g,i)/MIN)));
    const w=when.mode==='arrive'?c.filter(g=>g.dep===Math.max(...c.map(x=>x.dep))):c.filter(g=>Math.floor(at(g,i)/MIN)===m);
    w.forEach(g=>g.wins.push(i));keep.best[i]=w.reduce((a,b)=>b.dep>a.dep?b:a);
  }
  for(const g of keep)g.all=ids.length>1&&ids.every(i=>g.wins.includes(i));
  return keep.sort((a,b)=>a.dep-b.dep);
}
function unit(by,k){
  const list=Object.entries(by).map(([ics,j])=>({ics,j})).sort((a,b)=>(a.j.bad-b.j.bad)||a.j.arr-b.j.arr);
  return{k,by,list,dep:Math.min(...list.map(x=>x.j.dep)),wins:[],all:false};
}
/* Purley is on the way to most of the others, so the soonest train there should not decide which train to suggest for all four */
const lead=g=>g.list.find(x=>x.ics!==PURLEY)||g.list[0],onlyPurley=g=>lead(g).ics===PURLEY;
const firstBest=gs=>when.mode==='arrive'?gs.reduce((a,b)=>(b.list.length-a.list.length||b.dep-a.dep)>0?b:a):gs.reduce((a,b)=>{const x=lead(a).j,y=lead(b).j;return(onlyPurley(b)-onlyPurley(a)||(y.bad-x.bad)||Math.floor(y.arr/MIN)-Math.floor(x.arr/MIN)||(b.all?0:1)-(a.all?0:1)||a.dep-b.dep)<0?b:a});
/* The part of the trip every destination shares. If one stays on a train that another leaves, the shared part ends where the first gets off. */
function split(g){
  const v=g.list.map(x=>({...x,legs:x.j.legs.map((l,i)=>({...l,i}))}));
  let n=0;
  for(;;n++){
    const at=v.map(x=>x.legs[n]);if(at.some(l=>!l)||!at.every(l=>same(l,at[0])))break;
    if(new Set(at.map(l=>l.toIcs)).size>1){
      const s=at.reduce((a,b)=>a.arr<=b.arr?a:b);
      for(const x of v){const l=x.legs[n];if(l.toIcs!==s.toIcs)x.legs.splice(n,1,{...l,to:s.to,toIcs:s.toIcs,toId:s.toId,arr:s.arr,part:s.part},{...l,from:s.to,fromIcs:s.toIcs,dep:s.arr,stay:true,platform:''})}
      n++;break;
    }
  }
  return{trunk:v[0].legs.slice(0,n),ends:v.map(x=>({...x,rest:x.legs.slice(n)}))};
}

/* ---------- Cards side by side, moved by swiping or by the slider at the bottom ---------- */
const pager=$('pager'),panels=[...pager.children],tabs=[...$('tabs').querySelectorAll('button')];
const cards=()=>outbound?2:3;  // East Croydon has a card only on the way home
let page=0,settled=0,settling,drag=null;
const wide=()=>pager.clientWidth||1,spotOf=()=>Math.min(cards()-1,Math.max(0,pager.scrollLeft/wide()));
const calm=matchMedia('(prefers-reduced-motion:reduce)');
function slide(){
  const x=spotOf();page=Math.round(x);
  $('tabs').style.setProperty('--at',x);
  // Only as tall as the cards in view, so a short card leaves no gap below it
  pager.style.height=Math.max(panels[Math.floor(x+.01)].offsetHeight,panels[Math.ceil(Math.max(0,x-.01))].offsetHeight)+'px';
  tabs.forEach((t,i)=>t.setAttribute('aria-selected',i===page));
  clearTimeout(settling);settling=setTimeout(settle,140);
}
function settle(){
  if(drag?.on)return;
  pager.style.scrollSnapType='';panels.forEach((p,i)=>p.inert=i!==page);tabs.forEach((t,i)=>t.tabIndex=i===page?0:-1);
  if(page===settled)return;settled=page;
  const top=pager.getBoundingClientRect().top+scrollY-document.querySelector('header').offsetHeight;if(scrollY>top)scrollTo(0,top);
}
const go=i=>pager.scrollTo({left:i*wide(),behavior:calm.matches?'auto':'smooth'});
pager.addEventListener('scroll',slide,{passive:true});
new ResizeObserver(slide).observe(panels[0]);new ResizeObserver(slide).observe(panels[1]);new ResizeObserver(slide).observe(panels[2]);
addEventListener('resize',()=>{pager.scrollLeft=settled*wide();slide()});
$('tabs').addEventListener('click',e=>{const i=tabs.indexOf(e.target.closest('button'));if(i>=0)go(i)});
$('tabs').addEventListener('keydown',e=>{const d={ArrowRight:1,ArrowLeft:-1}[e.key];if(!d)return;const i=Math.min(cards()-1,Math.max(0,page+d));go(i);tabs[i].focus()});
$('tabs').addEventListener('pointerdown',e=>{drag={x:e.clientX}});
$('tabs').addEventListener('pointermove',e=>{
  if(!drag||(!drag.on&&Math.abs(e.clientX-drag.x)<6))return;
  if(!drag.on){drag.on=true;$('tabs').classList.add('held');$('tabs').setPointerCapture(e.pointerId);pager.style.scrollSnapType='none'}
  const b=$('tabs').getBoundingClientRect();pager.scrollLeft=((e.clientX-b.left)/b.width*cards()-.5)*wide();
});
for(const t of['pointerup','pointercancel'])$('tabs').addEventListener(t,()=>{const on=drag?.on;drag=null;$('tabs').classList.remove('held');if(on){go(page);slide()}});

/* ---------- Drawing ---------- */
const HOMEKEY='home',open={[ECR[0].ics]:true};
const isBus=l=>/bus/.test(l.mode);
const SHORT={'South Western Railway':'SWR'};
const lineLabel=l=>SHORT[l.lineName]||(l.mode==='replacement-bus'?'Replacement bus':isBus(l)?'Bus '+l.lineName:l.mode==='tube'?l.lineName+' line':l.mode==='tram'?'Tram':l.lineName);
/* Where the train is heading, as the station boards show it */
const heading=l=>isBus(l)||!l.toward?'to '+l.to:'towards '+l.toward;
/* Which part of a splitting train to sit in, and where it splits */
const partOf=l=>{const p=l.part;return!p?'':p.where?`${p.where} ${p.n?p.n+' coaches':'part'}, splits at ${p.at}`:`splits at ${p.at}, check you are in the ${p.end} part`};
const seat=l=>{const t=partOf(l);return t?`<span class="part">${esc(t[0].toUpperCase()+t.slice(1))}</span>`:''};
const late=l=>timed(l)&&l.live&&!l.stay?Math.round((l.dep-l.sdep)/MIN):0;
const startName=l=>outbound?l.from:origin?.name||'Start';
const nameOf=ics=>[...HOME,...ECR].find(d=>d.ics===ics).name;
/* Quiet when all is well: a green time is live and on time. Words appear only when something is wrong. */
const tone=l=>l.cancelled||l.missed?'bad':l.stay?'':l.unknownDelay||late(l)>0?'late':l.live&&!l.stay?'ok':'';
/* Stations announce a train by its timetabled time, so that is what names it. A late one shows that time struck through, then the new one. */
const called=l=>hm(timed(l)&&!l.stay?l.sdep:l.dep);
const clock=(l,t=l.dep)=>`${late(l)>0?`<s aria-label="Due ${hm(l.sdep)}">${hm(l.sdep)}</s>`:''}<time class="${tone(l)}">${hm(t)}</time>`;
function trouble(l){
  if(l.cancelled)return'<span class="bad">Cancelled</span>';
  if(l.missed)return'<span class="bad">Connection missed</span>';
  if(l.stay)return'';
  if(l.unknownDelay)return'<span class="late">Delayed</span>';
  if(late(l)>0)return'';  // the struck-through time says it
  return l.mode==='national-rail'&&!l.live&&!far(l.sdep)?'<span>Not live yet</span>':'';
}
function platform(l){
  if(!ride(l)||isBus(l)||l.stay||(l.mode==='tram'&&!l.platform))return'';
  if(!l.platform&&!l.live&&far(l.dep))return'';
  return l.platform?`<span class="plat"><small>Plat</small>${esc(l.platform)}</span>`:`<span class="plat none"><small>Plat</small>${l.live?'TBC':'?'}</span>`;
}
const col=l=>COL[l.line]||'#7b8783';
const half=(l,w)=>l?`<i class="${w}${ride(l)?'':' foot'}${l.cancelled||l.missed?' broken':''}" data-line="${esc(l.line)}" style="--c:${col(l)}"></i>`:'';
/* Time between arriving and the next train, and the time TfL allows for that change (a fixed figure per station) */
function changing(p,n,walk=0){
  const gap=Math.round((n.dep-p.arr)/MIN),need=walk||allowance(p,n);
  return{gap,need,tight:gap<Math.max(4,need)};
}
function timeline(L,who){
  return`<ol class="tl">${[...L,null].map((n,k)=>{
    const p=L[k-1],gap=p&&n?Math.round((n.dep-p.arr)/MIN):0,two=gap>=1,m=n?Math.max(0,Math.round((n.arr-n.dep)/MIN)):0;
    const name=!p?(!ride(n)?startName(n):n.from):n&&ride(n)?n.from:p.to,ch=two&&ride(n)&&ride(p)&&!n.stay?changing(p,n):null,tight=ch?.tight;
    const info=!n?'':ride(n)?`<div class="ride">${n.stay?'Stay on, ':''}${esc(lineLabel(n))} ${esc(heading(n))}${seat(n)}${ch&&ch.gap<ch.need?`<span class="late">TfL allows ${ch.need} to change</span>`:''}${trouble(n)}${n.reason&&tone(n)&&tone(n)!=='ok'?`<span>${esc(n.reason)}</span>`:''}${n.stay?'':`<button class="swap" data-who="${who}" data-i="${n.i}" aria-label="See other trains instead of the ${called(n)} from ${esc(n.from)}">Other trains</button>`}</div>`:`<div class="ride">Walk ${minutes(m)}</div>`;
    return`<li class="node${two?' two':''}${two&&late(n)>0?' moved':''}${n?'':' end'}"${n?` style="min-height:${ride(n)?Math.round(92+Math.min(m,50)*.4):60}px"`:''}><div class="when">${two?`<span class="was">${hm(p.arr)}</span><span class="gap${tight?' late':''}" aria-label="${minutes(gap)} to change">${minutes(gap)}</span>`:''}${n?clock(n):`<time>${hm(p.arr)}</time>`}</div><div class="rail">${half(p,'up')}${n?half(n,'down'):''}<b></b></div><div class="place"><strong>${esc(name)}</strong>${info}</div>${n?platform(n):''}</li>`;
  }).join('')}</ol>`;
}
/* The same line, compact: one row per train, with the time to change between them */
function miniLine(j){
  const L=j.legs,out=[],link=(t,late)=>out.push(`<li class="hop"><span></span><div class="rail"><i class="full foot"></i></div><span class="${late?'late':''}">${t}</span></li>`);
  const node=(time,train,name,up,down,extra='',plat='')=>out.push(`<li class="node${down?'':' end'}"><div class="when">${train?clock(train):`<time>${hm(time)}</time>`}</div><div class="rail">${up}${down}<b></b></div><div class="place"><strong>${esc(name)}</strong></div>${plat}${extra}</li>`);
  const foot=w=>`<i class="${w} foot"></i>`,mins=l=>Math.max(1,Math.round((l.arr-l.dep)/MIN));
  let prev=null,walk=0;
  L.forEach((l,i)=>{
    if(!ride(l)){
      if(prev&&L.slice(i+1).some(ride)){walk+=mins(l);return}
      if(!i)node(l.dep,null,startName(l),'',foot('down'));
      const n=L[i+1],spare=n?Math.round((n.dep-l.arr)/MIN):0;
      if(prev)node(prev.arr,null,prev.to,half(prev,'up'),foot('down'));
      link(`Walk ${minutes(mins(l))}${n&&spare>0?`, ${minutes(spare)} to spare`:''}`);prev=null;return;
    }
    if(prev){const x=changing(prev,l,walk);link(`${minutes(Math.max(0,x.gap))} to change${walk?`, ${minutes(walk)} walk`:!x.need?'':x.gap<x.need?`, TfL allows ${x.need}`:`, ${x.need} needed`}`,x.tight)}
    node(l.dep,l,l.from,i?foot('up'):'',half(l,'down'),`<div class="ride">${pill(l)}<span>${esc(heading(l))}</span>${seat(l)}${trouble(l)}</div>`,platform(l));
    prev=l;walk=0;
  });
  const z=L.at(-1);node(z.arr,null,z.to,ride(z)?half(z,'up'):foot('up'),'');
  return`<ol class="tl mini">${out.join('')}</ol>`;
}
/* What follows the first onward train */
function how(rest){
  const r=rest.filter(ride),w=rest.at(-1);
  return[...r.slice(1).map(l=>isBus(l)?`${lineLabel(l)} from ${l.from} ${called(l)}`:`Change at ${l.from}: ${called(l)}${late(l)>0?` (now ${hm(l.dep)})`:''} ${lineLabel(l)} ${heading(l)}${l.part?` (${partOf(l)})`:''}`),r.length&&!ride(w)?`${minutes(Math.round((w.arr-w.dep)/MIN))} walk at the end`:''].filter(Boolean).join(', ');
}
function pill(l){
  const c=COL[l.line]||'#5f6b66',n=i=>{const v=parseInt((c.length===4?c.replace(/\w/g,'$&$&'):c).slice(i,i+2),16)/255;return v<=.04045?v/12.92:((v+.055)/1.055)**2.4},y=.2126*n(1)+.7152*n(3)+.0722*n(5);
  return`<span class="pill" data-line="${esc(l.line)}" style="--c:${c};--t:${1.05/(y+.05)>(y+.05)/.05?'#fff':'#000'}">${esc(lineLabel(l))}</span>`;
}
/* Says so when a different first train would do better for this station */
function rival(e,g){
  const gs=groups[HOMEKEY],b=gs?.best?.[e.ics];if(!b||b===g||customs[HOMEKEY]?.g||data.partial||b.dep<=g.dep)return'';
  const d=Math.round((e.j.arr-b.by[e.ics].arr)/MIN),t=called(firstRide(b.by[e.ics])),x=`data-key="${HOMEKEY}" data-id="${esc(b.k)}"`;
  if(when.mode==='arrive')return`<button class="rival" ${x}>You can leave later: the ${t} arrives ${hm(b.by[e.ics].arr)}</button>`;
  return d>0?`<button class="rival fast" ${x}>Take the ${t} instead: ${minutes(d)} sooner</button>`:d===0?`<button class="rival" ${x}>The ${t} arrives at the same time</button>`:'';
}
function endCard(e,g,from){
  const id=HOMEKEY+e.ics,r=e.rest.filter(ride),f=r[0],on=!!open[id],h=how(e.rest),w=e.rest.at(-1),ch=from&&f&&e.rest[0]===f&&ride(from)&&!f.stay?changing(from,f):null;
  const line=!e.rest.length?'<span>Get off here</span>':!f?`<span>Walk ${minutes(Math.round((w.arr-e.rest[0].dep)/MIN))}</span>`:f.stay?`<span class="pill same">Stay on the train</span>`:`${clock(f)}${pill(f)}${platform(f)}<span class="to">${esc(heading(f))}</span>`;
  return`<li class="pick${on?' on':''}"><button class="go" data-open="${id}" aria-expanded="${on}"><span class="name"><strong>${esc(nameOf(e.ics))}</strong><span class="arr${e.j.bad?' bad':''}">${hm(e.j.arr)}</span></span><span class="line">${line}</span>${f?seat(f)+trouble(f):''}${ch?.tight?`<span class="late">${minutes(ch.gap)} to change${ch.gap<ch.need?`, TfL allows ${ch.need}`:''}</span>`:''}${h?`<span class="then">${esc(h)}</span>`:''}${cancelled(e.lost)}</button>${rival(e,g)}${on&&e.rest.length?timeline(e.rest,e.ics):''}</li>`;
}
/* When no single first train is best for every station, say which is best for each */
function verdict(gs){
  if(!gs?.best||data.partial||gs.some(g=>g.all))return'';
  const m=new Map();for(const[i,g]of Object.entries(gs.best)){if(!m.has(g))m.set(g,[]);m.get(g).push(i)}
  if(m.size<2)return'';
  return`<div class="verdict"><strong>${when.mode==='arrive'?'The last train differs by station':'The best first train differs by station'}</strong>${[...m].sort((a,b)=>a[0].dep-b[0].dep).map(([g,is])=>`<button data-key="${HOMEKEY}" data-id="${esc(g.k)}"><time>${called(firstRide(g.by[is[0]]))}</time><span>${is.sort((a,b)=>g.by[a].arr-g.by[b].arr).map(i=>`${esc(nameOf(i))} <b>${hm(g.by[i].arr)}</b>`).join('<br>')}</span></button>`).join('')}</div>`;
}
const dayName=t=>{const d=Math.floor(t/864e5)-Math.floor(now()/864e5);return d===0?'at ':d===1?'tomorrow ':new Date(t).toLocaleDateString('en-GB',{weekday:'short',timeZone:'UTC'})+' '};
const words=a=>a.length<2?a.join(''):a.slice(0,-1).join(', ')+' and '+a.at(-1);
function headline(g,own){
  const f=firstRide(g.list[0].j),go=leaving(g.dep,!ride(g.list[0].j.legs[0]));
  const why=own?'Your choice':data.partial?'':g.all?(when.mode==='arrive'?'Last train for all four':'Best for all four'):g.wins.length?(when.mode==='arrive'?'Last train for ':'Best for ')+words(g.wins.map(nameOf)):'';
  const p=price(g);
  return`<h3 class="num">${ride(f)?`${called(f)} from ${esc(f.from)}`:'Walk'}</h3><p class="sub">${[why?`<b>${esc(why)}</b>`:'',late(f)>0?`<span class="late">now ${hm(f.dep)}</span>`:'',go,p].filter(Boolean).join(' · ')}</p>`;
}
const chips=(key,gs,g)=>customs[key]?.g?`<div class="opts"><button data-key="${key}" data-id="" class="wide">Back to suggestions</button></div>`:gs.length>1?`<div class="opts" role="group" aria-label="First train">${near5(gs,g).map(x=>`<button data-key="${key}" data-id="${esc(x.k)}" aria-pressed="${x===g}" class="${x.list[0].j.bad?'x':''}" aria-label="First train ${called(firstRide(x.list[0].j))}">${called(firstRide(x.list[0].j))}</button>`).join('')}</div>`:'';
/* Five first trains to show, always including the chosen one: the soonest five, or the last five when arriving by a time */
const near5=(gs,g)=>{const at=gs.indexOf(g),n=gs.length,i=when.mode==='arrive'?Math.min(Math.max(0,n-5),Math.max(0,at)):Math.max(0,at-4);return gs.slice(i,i+5)};
let groups={};
function current(key){return customs[key]?.g||groups[key]?.find(g=>g.k===picks[key])||(groups[key]?.length?(quick&&key===HOMEKEY&&when.mode!=='arrive'&&(topPick(x=>x.ics!==PURLEY)||topPick())?.g)||firstBest(groups[key]):null)}
/* Leaving home, when trains from different stations leave and arrive at the same minute, prefer the stations in this order */
const PREFER=['1001538','1001072',WHYTELEAFE,PURLEY],tie=(a,b)=>outbound?PREFER.indexOf(a)-PREFER.indexOf(b):0;
/* The one quickest way: soonest arrival, or the latest departure when arriving by a time. ok narrows the choice. */
function topPick(ok=()=>true){
  const all=(outbound?HOME.map(h=>h.ics):[HOMEKEY]).flatMap(k=>groups[k]||[]).flatMap(g=>g.list.filter(x=>!x.j.bad&&ok(x)).map(x=>({g,...x}))),min=t=>Math.floor(t/MIN),n=x=>x.j.legs.filter(ride).length;
  if(!all.length)return null;
  const top=all.reduce((p,q)=>((when.mode==='arrive'?min(q.g.dep)-min(p.g.dep)||min(p.j.arr)-min(q.j.arr):min(p.j.arr)-min(q.j.arr)||min(q.g.dep)-min(p.g.dep))||tie(p.ics,q.ics)||n(p)-n(q))>0?q:p);
  if(!quick||when.mode==='arrive')return top;
  // Tight changes: do not set off earlier just to arrive up to 3 min sooner. Take the latest start that arrives about as soon.
  const best=all.filter(x=>{const l=min(x.j.arr)-min(top.j.arr);return l<=3&&min(x.g.dep)-min(top.g.dep)>l}).reduce((p,q)=>(!p||min(q.g.dep)-min(p.g.dep)||min(p.j.arr)-min(q.j.arr)||tie(p.ics,q.ics)||n(p)-n(q))>0?q:p,null);
  if(!best)return top;
  const gain=min(best.j.arr)-min(top.j.arr);
  return{...best,note:gain?`Leaving ${minutes(min(best.g.dep)-min(top.g.dep))} earlier would arrive only ${minutes(gain)} sooner`:''};
}
/* The cancelled train that would have beaten what is on offer, if any: sooner there, or leaving later when arriving by a time */
function beaten(ds,best){
  const m=t=>Math.floor(t/MIN),late=when.mode==='arrive',running=new Set(data.flatMap(d=>d.js||[]).flatMap(j=>j.legs.filter(l=>ride(l)&&!l.cancelled).map(train)));
  if(data.partial)return null;
  return ds.flatMap(d=>(d.lost||[]).map(x=>({...x,ics:d.dest.ics}))).filter(x=>x.dep>=start0()-1.5*MIN&&!running.has(x.k)&&(!trains||!x.tube)&&(!avoid||x.zone<=(best?.zone??1))&&(!late||x.arr<=when.t+MIN/2)&&(!best||(late?m(x.dep)>m(best.dep):m(x.arr)<m(best.arr))))
    .sort((x,y)=>(late?m(y.dep)-m(x.dep):m(x.arr)-m(y.arr)||m(y.dep)-m(x.dep))||tie(x.ics,y.ics))[0]||null;
}
/* The best on offer for one station, whichever first train is being looked at */
function bestOf(ics){
  const js=(groups[outbound?ics:HOMEKEY]||[]).map(g=>g.by[ics]).filter(j=>j&&!j.bad);
  return js.length?js.reduce((p,q)=>(when.mode==='arrive'?q.dep>p.dep:q.arr<p.arr)?q:p):null;
}
const cancelled=(x,at)=>x?`<span class="lost"><b>Cancelled</b> ${hm(x.l.sdep)} ${esc(lineLabel(x.l))}${x.l.fromIcs===(at||origin.ics)?'':' from '+esc(x.l.from)} ${esc(heading(x.l))}</span>`:'';
/* With a walk first, this is the latest time to set off, so it says "within" or "by" */
function leaving(t,walk){const w=Math.round((t-now())/MIN),d=dayName(t);if(outbound)return w<-1?'Already left':w<=0?'Departs now':w<60?`Departs in ${minutes(w)}`:`Departs ${d}${hm(t)}`;return w<-1?'On the way':w<=0?'Leave now':w<60?`Leave ${walk?'within':'in'} ${minutes(w)}`:`Leave ${walk&&d==='at '?'by ':d}${hm(t)}`}
/* Going out, when to be at the station matters as much as when you arrive, so both are shown alike */
const span=j=>`<span class="arr span${j.bad?' bad':''}">${ride(j.legs[0])?clock(j.legs[0]):`<time>${hm(j.dep)}</time>`}<i role="img" aria-label="to">→</i>${hm(j.arr)}</span>`;
function topCard(){
  const b=topPick();if(!b)return'';
  const p=price({list:[{j:b.j}]}),o=outbound&&!data.partial&&topPick(x=>Math.floor(x.j.dep/MIN)>Math.floor(b.j.dep/MIN));  // what to catch if you miss it, so it must leave later
  return`<article class="top"><div class="name"><h3>${outbound?'From ':''}${esc(nameOf(b.ics))}</h3>${outbound?span(b.j):`<span class="arr">${hm(b.j.arr)}</span>`}</div><p class="sub">${[data.partial?'Still checking':'',`<b>${leaving(b.j.dep,!ride(b.j.legs[0]))}</b>`,p].filter(Boolean).join(' · ')}</p>${b.note?`<p class="sub">${b.note}</p>`:''}${cancelled(beaten(data.slice(0,N),b.j))}${miniLine(b.j)}${o?`<p class="sub next">Next best: ${esc(nameOf(o.ics))}, ${clock(firstRide(o.j))} to ${hm(o.j.arr)}</p>`:''}</article>`;
}
/* Only where to change. The times and trains are in the timeline when the card is opened. */
function brief(j){
  const r=j.legs.filter(ride).slice(1),w=j.legs.at(-1);
  return[r.length?'Change at '+words(r.map(l=>l.from)):'',ride(j.legs[0])&&!ride(w)?`${r.length?'then w':'W'}alk ${minutes(Math.round((w.arr-w.dep)/MIN))}`:''].filter(Boolean).join(', ');
}
/* Going out: one row for each station, best first. Each opens to its own trains. */
function outCard(){
  const at=d=>{const g=groups[d.dest.ics];return g?.length?firstBest(g).list[0].j:null},m=t=>Math.floor(t/MIN),sort=(x,y)=>when.mode==='arrive'?m(y.dep)-m(x.dep)||m(x.arr)-m(y.arr):m(x.arr)-m(y.arr)||m(y.dep)-m(x.dep);
  const rows=data.map(d=>({d,j:at(d)})).sort((a,b)=>!a.j||!b.j?!a.j-!b.j:(a.j.bad-b.j.bad)||sort(a.j,b.j)||tie(a.d.dest.ics,b.d.dest.ics));
  const gone=data.filter(d=>d.stale||(d.err&&!d.js));
  return`<ul class="ends stations" aria-label="Your stations, quickest first">${rows.filter(r=>r.j||!(r.d.err||r.d.stale)).map(({d})=>{
    const key=d.dest.ics,g=current(key),name=`<strong>${esc(d.dest.name)}</strong>`;
    if(!g)return`<li class="pick none"><div class="go"><span class="name">${name}</span><span class="line">${d.here?'This is your destination':d.wait?'Finding trains':'No train route found right now'}</span></div></li>`;
    const j=g.list[0].j,f=firstRide(j),on=!!open[key],h=brief(j);
    const line=ride(f)?`${f===j.legs[0]?'':clock(f)}${pill(f)}${platform(f)}<span class="to">${esc(heading(f))}</span>`:`<span>Walk ${minutes(Math.round((j.arr-j.dep)/MIN))}</span>`;
    return`<li class="pick${on?' on':''}"><button class="go" data-open="${key}" aria-expanded="${on}"><span class="name">${name}${span(j)}</span><span class="line">${line}</span>${ride(f)?seat(f)+trouble(f):''}${h?`<span class="then">${esc(h)}</span>`:''}${cancelled(beaten([d],bestOf(key)),key)}</button>${on?`<div class="more">${chips(key,groups[key],g)}</div>`+timeline(j.legs.map((l,i)=>({...l,i})),key):''}</li>`}).join('')}</ul>${gone.length?`<p class="sub late gone">${esc(words(gone.map(d=>d.dest.name)))} did not update.</p>`:''}`;
}
function homeCard(){
  const ds=data.slice(0,N),g=current(HOMEKEY),gone=ds.filter(d=>d.err||d.stale),here=ds.find(d=>d.here);
  if(!g)return`<article><p class="sub">${ds.some(d=>d.err)?'Could not load these routes.':'No train route found right now.'}</p></article>`;
  const{trunk,ends}=split(g),hub=trunk.length?trunk.at(-1).to:ends[0].rest[0]?.from,wait=ds.filter(d=>d.wait&&!d.js?.length&&!g.by[d.dest.ics]);
  // One cancelled train often affects several stations, so say that once at the top
  const off=ds.map(d=>beaten([d],bestOf(d.dest.ics))).filter(Boolean),wide=new Map();for(const x of off)wide.set(x.k,[...(wide.get(x.k)||[]),x]);
  const top=[...wide.values()].filter(v=>v.length>1).map(v=>v[0]);for(const e of ends)e.lost=off.find(x=>x.ics===e.ics&&wide.get(x.k).length===1);
  return`<article>${verdict(customs[HOMEKEY]?.g?null:groups[HOMEKEY])}${headline(g,customs[HOMEKEY]?.g)}${top.map(x=>cancelled(x)).join('')}${chips(HOMEKEY,groups[HOMEKEY],g)}${trunk.length?timeline(trunk,HOMEKEY):''}<h4>${ends.length>1?`From ${esc(hub||'here')}, choose one`:'Then'}</h4><ul class="ends" aria-label="Stations by arrival time">${ends.map(e=>endCard(e,g,trunk.at(-1))).join('')}</ul>${wait.length?`<p class="sub">Checking ${esc(words(wait.map(d=>d.dest.name)))}</p>`:''}${ds.filter(d=>!d.here&&!d.wait&&!g.by[d.dest.ics]).map(d=>{const o=groups[HOMEKEY].filter(x=>x.by[d.dest.ics]).sort((p,q)=>p.by[d.dest.ics].arr-q.by[d.dest.ics].arr)[0];return o?`<p class="sub">For ${esc(d.dest.name)}, take the ${called(firstRide(o.by[d.dest.ics]))} from ${esc(firstRide(o.by[d.dest.ics]).from)}, arriving ${hm(o.by[d.dest.ics].arr)}.</p>`:''}).join('')}${here?`<p class="sub">You are starting at ${esc(here.dest.name)}.</p>`:''}${gone.length?`<p class="sub late">${esc(words(gone.map(d=>d.dest.name)))} did not update.</p>`:''}</article>`;
}
function ecrCard(){
  const d=data[N],key=d.dest.ics,g=current(key);
  if(d.here)return'<article><p class="sub">You are starting here.</p></article>';
  if(!g&&d.wait)return'<article><p class="sub">Finding trains</p></article>';
  if(!g)return`<article><p class="sub">${d.err?'Could not load this route.':'No train route found right now.'}</p></article>`;
  const j=g.list[0].j,on=!!open[key],r=j.legs.filter(ride);
  return`<article><button class="fold" data-open="${key}" aria-expanded="${on}"><span><strong class="num">${ride(firstRide(j))?`${called(firstRide(j))} from ${esc(firstRide(j).from)}`:'Walk'}</strong><span class="sub">${late(firstRide(j))>0?`<span class="late">Now ${hm(firstRide(j).dep)}</span> · `:''}${customs[key]?.g?'<b>Your choice</b> · ':''}${r.length>1?'Change at '+esc(words(r.slice(1).map(l=>l.from))):r.length?esc(lineLabel(r[0]))+', direct':''}</span></span><span class="arr${j.bad?' bad':''}">${hm(j.arr)}</span></button>${on?chips(key,groups[key],g)+timeline(j.legs.map((l,i)=>({...l,i})),key):''}</article>`;
}
function render(){
  const empty=`<article class="wait">Set a ${outbound?'destination':'starting point'} to see trains.</article>`, wait='<article class="wait">Finding trains</article>';
  if(!data){$('best').innerHTML=$('home').innerHTML=$('ecr').innerHTML=origin?wait:empty;$('keynote').hidden=true;$('zonenote').textContent='';$('trainnote').textContent='';$('trainnote').className='';return}
  if(outbound){const js=data.flatMap(d=>d.js||[]);groups=Object.fromEntries(data.map(d=>[d.dest.ics,group([d],[],js.filter(j=>!d.js?.includes(j)&&(!avoid||j.zone<=Math.min(1,...(d.js||[]).map(x=>x.zone)))).map(j=>({j,ics:d.dest.ics})))]))}
  else groups={[HOMEKEY]:group(data.slice(0,N),(data[N].js||[]),data.next||[]),[ECR[0].ics]:group(data.slice(N))};
  $('best').innerHTML=topCard()||`<article><p class="sub">${data.partial?'Finding trains':data.slice(0,N).some(d=>d.err)?'Could not load these routes.':'No train route found right now.'}</p></article>`;$('besth').textContent=when.mode==='arrive'?'Latest you can leave':'Quickest';tabs[0].textContent=when.mode==='arrive'?'Latest':'Quickest';$('home').innerHTML=outbound?outCard():homeCard();$('ecr').innerHTML=outbound?'':ecrCard();
  const none=trains&&!data.partial&&data.slice(0,N).some(d=>d.js?.length)&&!data.slice(0,N).some(d=>d.js?.some(noTube));
  $('trainnote').textContent=none?'No train station within 20 mins’ walk, so all routes are shown':'';$('trainnote').className=none?'late':'';
  $('zonenote').textContent=fareNote();$('zonenote').className=avoid&&data.flatMap(d=>d.js||[]).some(j=>j.zone)?'late':'';
  $('keynote').hidden=!!key;
}
document.querySelector('main').addEventListener('click',e=>{
  const o=e.target.closest('[data-key]'),s=e.target.closest('.swap'),f=e.target.closest('[data-open]');let sel;
  if(s)return openSheet(s.dataset.who,+s.dataset.i);
  if(f){open[f.dataset.open]=!open[f.dataset.open];sel=`[data-open="${f.dataset.open}"]`}
  else if(o){const k=o.dataset.key;if(customs[k]){delete customs[k];saveCustoms()}picks[k]=o.dataset.id||undefined;sel='#'+(outbound||k===HOMEKEY?'home':'ecr')+' .opts [aria-pressed=true]';for(const x in open)if(x.startsWith(HOMEKEY)&&k===HOMEKEY)open[x]=false}
  else return;
  render();document.querySelector(sel)?.focus({preventScroll:true});
});

/* ---------- Fares ---------- */
let fare=null;
const HOLIDAYS=['2026-12-25','2026-12-28','2027-01-01','2027-03-26','2027-03-29','2027-05-03','2027-05-31','2027-08-30','2027-12-27','2027-12-28'];
/* into: TfL charges off-peak in the evening for a trip from outside Zone 1 to a station in it */
const peak=(t,into)=>{const d=new Date(t);if(HOLIDAYS.includes(d.toISOString().slice(0,10)))return false;const w=d.getUTCDay(),m=d.getUTCHours()*60+d.getUTCMinutes();return w>0&&w<6&&((m>=390&&m<570)||(!into&&m>=960&&m<1140))};
/* Going out, the fare depends on the last station. All four home stations are in Zone 6 and cost the same. */
const fares={},lastRide=j=>j.legs.findLast(ride);
const fareOf=j=>outbound?fares[lastRide(j)?.toId]:fare;
const peakOf=j=>peak(firstRide(j).dep,outbound&&ZONE1.has(lastRide(j)?.toId))?'peak':'off';
async function loadFare(){
  if(outbound){
    const ids=new Set((data||[]).flatMap(d=>d.js||[]).map(lastRide).filter(l=>l&&!isBus(l)&&/^9[14]0G/.test(l.toId)&&!(l.toId in fares)).map(l=>l.toId));
    await Promise.all([...ids].map(async id=>{fares[id]=await fareTo('910GUWRLNGH',id,id).catch(()=>null)}));
    return;
  }
  const j=data?.slice(0,N).flatMap(d=>d.js||[])[0],from=j&&firstRide(j).fromId;
  if(!from){fare=null;return}if(fare?.from===from)return;
  try{fare=await fareTo(from,'910GUWRLNGH',from)}catch{fare=null}
}
/* end is the London end of the trip */
async function fareTo(from,to,end){
  const r=await getJSON(`${TFL}/Stoppoint/${from}/FareTo/${to}`);
  const cost=x=>{const o={};for(const t of x.ticketsAvailable||[])if(/pay as you go/i.test(t.ticketType?.type))o[/off/i.test(t.ticketTime?.type)?'off':'peak']=+t.cost;return o.off&&o.peak?o:null};
  const rows=r.flatMap(s=>s.rows.map(x=>({text:x.routeDescription||'',c:cost(x),main:/^Single/.test(s.header)}))).filter(x=>x.c);
  const main=rows.find(x=>x.main)?.c,away=rows.filter(x=>/^Avoiding Zone 1/i.test(x.text)).sort((a,b)=>a.c.off-b.c.off)[0]?.c,through=rows.filter(x=>!x.main&&/Zone 1/i.test(x.text)&&!/^Avoiding/i.test(x.text)).sort((a,b)=>b.c.off-a.c.off)[0]?.c;
  return{from,start1:ZONE1.has(end),cheap:away||(through&&!ZONE1.has(end)?main:null),dear:away?main:null,max:through};
}
let railcard=!!store.get('railcard');
/* 26-30 Railcard on Oyster: a third off off-peak fares, nothing off peak. TfL does not publish the rounded figure, so show the nearest 5p. */
const cost=(c,k)=>railcard&&k==='off'?Math.round(c.off*2/3*20)/20:c[k];
const pounds=n=>'£'+n.toFixed(2);
function price(g){
  const j=g.list[0].j,fare=fareOf(j);if(!fare)return'';const c=j.zone?fare.dear:fare.cheap;
  return c?pounds(cost(c,peakOf(j))):'';
}
function fareNote(){
  const js=data.flatMap(d=>d.js||[]);if(!js.length)return'';
  const g=outbound?topPick()?.g:current(HOMEKEY),fare=g&&fareOf(g.list[0].j);
  if(fare?.start1||(!fare&&js.every(j=>ZONE1.has(outbound?lastRide(j)?.toId:firstRide(j).fromId))))return avoid?outbound?'Going to Zone 1, so it cannot be avoided':'Starting in Zone 1, so it cannot be avoided':'';
  if(avoid&&js.every(j=>j.zone))return'No route avoiding Zone 1 found';
  const k=g?peakOf(g.list[0].j):'off',d=fare?.dear||fare?.max;
  return fare?.cheap&&d?`${avoid?'':'Avoiding Zone 1: '}${pounds(cost(fare.cheap,k))} instead of ${fare.dear?'':'up to '}${pounds(cost(d,k))}, ${k==='peak'?'peak'+(railcard?' (no Railcard discount)':''):'off-peak'+(railcard?' with Railcard':'')}`:'';
}

/* ---------- Changing one train ---------- */
let sheet=null;
function saveCustoms(){store.set('customs',Object.fromEntries(Object.entries(customs).map(([k,v])=>[k,{plans:v.plans}])))}
/* Keep everything before leg i and join a new onward journey to it. */
function join(before,onward){
  const b=before.map(l=>({...l}));
  if(b.length&&!b.some(ride)){let t=onward[0].dep;for(const l of [...b].reverse()){const d=l.arr-l.dep;l.arr=t;l.dep=t-d;t=l.dep}}
  return[...b,...onward.map(l=>({...l}))];
}
/* who: the shared part of the first section, one of its destinations, or East Croydon */
function openSheet(who,i){
  const box=outbound||who===ECR[0].ics?who:HOMEKEY,g=current(box);if(!g)return;
  const x=who===HOMEKEY?g.list[0]:g.list.find(e=>e.ics===who),j=x.j,l=j.legs[i],prev=j.legs[i-1],rode=j.legs.slice(0,i).some(ride);
  const walk=rode?0:j.legs.slice(0,i).reduce((n,y)=>n+y.arr-y.dep,0),ready=rode?Math.max(prev.arr,now()):(when.mode==='arrive'?Math.max(now(),g.dep-60*MIN):start0())+walk;
  sheet={box,i,dests:who===HOMEKEY?g.list.map(e=>e.ics):[who],before:j.plan.slice(0,i),leg:l,was:train(l),rode,ready,at:ready,opts:new Map(),busy:false};
  $('swh').textContent='From '+l.from;
  $('sws').textContent=(rode?`You arrive at ${hm(prev.arr)}`:walk?`${minutes(Math.round(walk/MIN))} walk away`:`Trains from ${hm(ready)}`)+(who===HOMEKEY?'':', going to '+(outbound?origin.name:nameOf(who)));
  drawSheet();$('swap').showModal();more();
}
/* Every direct train on this stretch, whoever runs it. The live board is complete; TfL's planner is the fallback. */
async function direct(l,from){
  const A=CRS[l.fromId.slice(4)],B=CRS[l.toId.slice(4)];
  if(l.mode==='national-rail'&&key&&!keyBad&&A&&B&&from-now()<115*MIN){
    const off=Math.min(119,Math.max(0,Math.floor((from-now())/MIN)-15));
    const b=await rdm(`GetDepBoardWithDetails/${A}?numRows=10&filterCrs=${B}&filterType=to&timeOffset=${off}&timeWindow=120`).catch(()=>null);
    const out=(b?.trainServices||[]).map(s=>{
      const sdep=near(s.std,from),cp=(s.subsequentCallingPoints||[]).flatMap(g=>g.callingPoint||[]).find(p=>p.crs===B),arr=near(cp?.st,sdep);if(!sdep||!arr)return null;
      return{...plain(l),sdep,dep:sdep,arr,mins:Math.round((arr-sdep)/MIN),line:s.operator.toLowerCase().replace(/ /g,'-'),lineName:s.operator,toward:clean(s.destination?.[0]?.locationName),etd:near(s.etd,sdep)||sdep};
    }).filter(Boolean);
    if(out.length)return out;
  }
  const js=await journeys({ics:l.toIcs},{from:l.fromIcs,at:from,any:true});
  return js.map(j=>j.legs.filter(ride)).filter(x=>x.length===1&&x[0].line===l.line).map(([x])=>({...x,etd:x.dep}));
}
const plain=({part,live,platform,next,cancelled,missed,unknownDelay,reason,etd,i,stay,ecr,...l})=>l;
async function more(){
  const s=sheet;if(!s||s.busy)return;s.busy=true;s.fail=false;drawSheet();
  const l=s.leg,from=Math.ceil(s.at/MIN)*MIN;
  try{
    const trains=(await direct(l,from)).filter(t=>t.etd>=from-MIN/2).sort((a,b)=>a.sdep-b.sdep),end=trains.at(-1)?.sdep;
    await Promise.all(s.dests.map(async ics=>{
      const last=(outbound?origin.ics&&l.toIcs===origin.ics:l.toIcs===ics),pool=[];let asked=0;
      const legs=(await plan(ics,{from:l.fromIcs,lat:l.lat,lon:l.lon,at:from})).map(w=>w.legs).filter(x=>!end||x[0].dep<=end);  // later ones wait for the next page, so the list has no gaps
      for(const t of trains){
        if(last){legs.push([plain(t)]);continue}
        const got=t.arr+(t.etd-t.sdep),ok=got+3*MIN,soonest=()=>pool.filter(w=>w.legs[0].dep>=got+(ride(w.legs[0])?minChange(t,w.legs[0]):3)*MIN).sort((a,b)=>a.legs.at(-1).arr-b.legs.at(-1).arr)[0];
        let next=soonest();
        if(!next&&asked<2){asked++;pool.push(...await plan(ics,{from:l.toIcs,lat:l.toLat,lon:l.toLon,at:Math.ceil(ok/MIN)*MIN}));next=soonest()}
        if(next)legs.push([plain(t),...next.legs]);
      }
      for(const j of await Promise.all(legs.map(x=>enrich({legs:join(s.before,x)})))){
        const x=j.legs.slice(s.i).find(ride);if(!x||(x.dep<s.ready-MIN/2&&!x.cancelled)||(!j.bad&&!fits(j,s.i)))continue;
        const k=train(x),o=s.opts.get(k)||{x,by:{}};s.opts.set(k,o);if(better(j,o.by[ics]))o.by[ics]=j;
      }
    }));
    for(const o of s.opts.values()){const js=Object.values(o.by);for(const{j,ics}of outbound?data.flatMap(d=>(d.js||[]).map(j=>({j,ics:s.box}))):data?.next||[])if(s.dests.includes(ics))for(const p of js)for(const t of via2(p,j,0,s.i))if(fits(t,s.i)&&better(t,o.by[ics]))o.by[ics]=t}
    s.at=Math.max(from+14*MIN,...trains.map(t=>t.sdep))+MIN;
  }catch{s.fail=true}
  s.busy=false;if(sheet===s)drawSheet();
}
const sheetRows=s=>[...s.opts.entries()].sort((a,b)=>a[1].x.sdep-b[1].x.sdep);
function drawSheet(){
  const s=sheet;if(!s)return;
  $('swl').innerHTML=sheetRows(s).map(([k,o])=>{
    const l=o.x,gap=s.rode?Math.round((l.dep-s.ready)/MIN):0,need=s.rode?allowance(s.before.at(-1),l):0,to=Object.entries(o.by).sort((a,b)=>(a[1].bad-b[1].bad)||a[1].arr-b[1].arr);
    return`<li><button data-k="${esc(k)}" ${k===s.was?'aria-current="true"':''}><span class="when">${clock(l)}</span><span class="mid"><strong>${esc(lineLabel(l))}</strong><span>${l.from!==s.leg.from?'from '+esc(l.from)+' ':''}${esc(heading(l))}</span>${seat(l)}${trouble(l)}${s.rode?`<span class="${gap<Math.max(4,need)?'late':''}">${minutes(gap)} to change${gap<need?`, TfL allows ${need}`:''}</span>`:''}</span>${platform(l)||'<span></span>'}<span class="outs">${to.map(([ics,j])=>`<span class="${j.bad?'bad':''}"><b>${hm(j.arr)}</b>${s.dests.length>1?' '+esc(nameOf(ics)):' arrive'}</span>`).join('')}</span></button></li>`}).join('');
  $('swm').textContent=s.busy?'Finding trains':s.fail?'Trains did not load. Try again.':s.opts.size?'':'No other trains found yet.';
  $('later').disabled=s.busy;$('later').textContent=s.fail?'Try again':'Later trains';
}
$('swl').addEventListener('click',e=>{
  const b=e.target.closest('button'),s=sheet;if(!b||!s)return;const o=s.opts.get(b.dataset.k),g=current(s.box);
  const by=s.dests.length>1?o.by:{...g.by,...o.by};
  customs[s.box]={plans:Object.fromEntries(Object.entries(by).map(([k,j])=>[k,j.plan])),g:unit(by,'own')};
  saveCustoms();$('swap').close();render();
});
$('later').onclick=more;$('swx').onclick=()=>$('swap').close();
$('swap').addEventListener('close',()=>{sheet=null});
$('swap').addEventListener('click',e=>{if(e.target===$('swap'))$('swap').close()});

/* ---------- Starting point ---------- */
const inLondon=(a,o)=>a>51.24&&a<51.72&&o>-.56&&o<.36;
const position=age=>new Promise((y,n)=>navigator.geolocation?navigator.geolocation.getCurrentPosition(y,n,{enableHighAccuracy:true,timeout:12000,maximumAge:age}):n({code:0}));
const gpsOrigin=p=>{const{latitude:a,longitude:o}=p.coords;return inLondon(a,o)?{gps:true,name:'Current location',lat:a,lon:o}:null};
function setOrigin(o){origin=o;store.set(outbound?'dest':'origin',o.gps?{gps:true,name:o.name,lat:o.lat,lon:o.lon}:o);data=null;picks={};fare=null;for(const k in customs)delete customs[k];saveCustoms();showOrigin();closeList();say('');render();refresh()}
/* Each direction remembers its own place. The first time, carry the other one over. */
function setOut(v){
  const was=origin;outbound=v;store.set('out',outbound||null);origin=store.get(outbound?'dest':'origin');
  if(!origin&&was&&!was.gps){origin=was;store.set(outbound?'dest':'origin',was)}
  run++;loading=false;updated=0;document.body.classList.remove('busy');
  data=null;picks={};fare=null;for(const k in customs)delete customs[k];saveCustoms();
  closeList();say('');recall();showOut();showOrigin();showWhen();render();stamp();refresh();
}
function showOut(){
  document.body.classList.toggle('out',outbound);document.documentElement.dataset.way=outbound?'out':'home';tint();
  $('way').firstElementChild.textContent=outbound?'To':'From';$('way').setAttribute('aria-label',outbound?'Going from your stations. Switch to going home':'Going home. Switch to going from your stations');
  $('q').setAttribute('aria-label',outbound?'Going to':'Starting from');$('locate').hidden=outbound;
  panels[2].hidden=tabs[2].hidden=outbound;$('tabs').style.setProperty('--n',cards());
  if(page>=cards())pager.scrollLeft=0;slide();
}
$('way').onclick=()=>setOut(!outbound);
function showOrigin(){$('q').value=origin?.name||'';$('locate').classList.toggle('on',!!origin?.gps)}
$('locate').onclick=async()=>{
  if(!isSecureContext){say('iPhone only shares location with sites opened over https. Type a starting point instead.');return}
  say('Finding your location');
  try{const o=gpsOrigin(await position(15000));if(o)setOrigin(o);else say('You appear to be outside London. Enter a London starting point.')}
  catch(e){say(e.code===1?'Location is turned off for this site. Allow it in Settings, or type a starting point.':'Could not find your location. Try again or type a starting point.')}
};
let found=[],sel=0,timer,sq=0;
async function search(q){
  const me=++sq, pc=q.replace(/\s/g,'').toUpperCase(), out=[];
  const jobs=[getJSON(`${TFL}/StopPoint/Search?query=${encodeURIComponent(q)}&modes=tube,national-rail,overground,elizabeth-line,dlr,tram&maxResults=6`).then(r=>r.matches.filter(m=>m.icsId&&inLondon(m.lat,m.lon)).slice(0,4).map(m=>({name:clean(m.name),sub:'Station',ics:m.icsId,lat:m.lat,lon:m.lon})))];
  if(/^[A-Z]{1,2}\d[A-Z\d]?\d[A-Z]{2}$/.test(pc))jobs.unshift(getJSON('https://api.postcodes.io/postcodes/'+pc).then(({result:r})=>inLondon(r.latitude,r.longitude)?[{name:r.postcode,sub:'Postcode, '+r.admin_district,lat:r.latitude,lon:r.longitude}]:[]));
  else jobs.push(getJSON(`https://photon.komoot.io/api/?q=${encodeURIComponent(q)}&limit=5&lang=en&lat=51.507&lon=-0.128&bbox=-0.55,51.25,0.35,51.71`).then(r=>r.features.filter(f=>!/station|bus_stop|halt/.test(f.properties.osm_value)).map(f=>{const p=f.properties,st=[p.housenumber,p.street].filter(Boolean).join(' ');return{name:p.name||st,sub:[...new Set([p.name?st:'',p.district||p.city,p.postcode])].filter(Boolean).join(', '),lat:f.geometry.coordinates[1],lon:f.geometry.coordinates[0]}}).filter(x=>x.name)));
  const rs=await Promise.allSettled(jobs);
  if(me!==sq)return null;
  const seen=new Set();for(const r of rs)if(r.status==='fulfilled')for(const x of r.value){const k=x.name+x.sub;if(!seen.has(k)){seen.add(k);out.push(x)}}
  return{list:out,fail:rs.every(r=>r.status==='rejected')};
}
function list(){
  $('results').innerHTML=found.map((f,i)=>`<li role="option" id="o${i}" aria-selected="${i===sel}" data-i="${i}">${esc(f.name)}<small>${esc(f.sub)}</small></li>`).join('');
  $('results').hidden=!found.length;$('q').setAttribute('aria-expanded',!!found.length);
  found.length?$('q').setAttribute('aria-activedescendant','o'+sel):$('q').removeAttribute('aria-activedescendant');
}
function closeList(){clearTimeout(timer);sq++;found=[];list()}
function choose(i){const f=found[i];if(!f)return;$('q').blur();setOrigin({name:f.name,ics:f.ics,lat:f.lat,lon:f.lon})}
async function doSearch(q,go){const r=await search(q);if(!r)return;found=r.list;sel=0;if(go&&found.length)return choose(0);list();say(found.length?'':r.fail?'Search is not responding. Check your connection.':'No match in London. Try a station or postcode.')}
$('q').addEventListener('input',()=>{clearTimeout(timer);const q=$('q').value.trim();if(q.length<3){closeList();return}timer=setTimeout(()=>doSearch(q),300)});
$('q').addEventListener('focus',()=>$('q').select());
$('q').addEventListener('blur',()=>setTimeout(()=>{if(document.activeElement!==$('q')){closeList();showOrigin()}},200));
$('q').addEventListener('keydown',e=>{if(e.key==='Escape'){$('q').blur()}else if(found.length&&(e.key==='ArrowDown'||e.key==='ArrowUp')){e.preventDefault();sel=(sel+(e.key==='ArrowDown'?1:-1)+found.length)%found.length;list();$('o'+sel).scrollIntoView({block:'nearest'})}});
$('search').addEventListener('submit',e=>{e.preventDefault();clearTimeout(timer);const q=$('q').value.trim();if(found.length)choose(sel);else if(q.length>1)doSearch(q,true)});
$('results').addEventListener('pointerdown',e=>e.preventDefault());
$('results').addEventListener('click',e=>{const li=e.target.closest('li');if(li)choose(+li.dataset.i)});

/* ---------- Choosing a time ---------- */
const pad=n=>String(n).padStart(2,'0');
function showWhen(){$('modes').firstElementChild.textContent=soon();$('when').textContent=when.mode==='now'?soon():`${when.mode==='leave'?'Leave':'Arrive by'} ${dayName(when.t).replace('at ','')}${hm(when.t)}`}
$('th').innerHTML=Array.from({length:24},(_,i)=>`<option value="${i}">${pad(i)}</option>`).join('');
$('tm').innerHTML=Array.from({length:12},(_,i)=>`<option value="${i*5}">${pad(i*5)}</option>`).join('');
let mode='now';
function setMode(m){mode=m;for(const b of $('modes').children)b.setAttribute('aria-pressed',b.dataset.m===m);$('clock').hidden=m==='now'}
$('modes').onclick=e=>{const b=e.target.closest('button');if(b)setMode(b.dataset.m)};
$('when').onclick=()=>{
  const day=Math.floor(now()/864e5)*864e5,t=when.mode==='now'?Math.ceil(now()/(5*MIN))*5*MIN:when.t,d=new Date(t);
  $('td').innerHTML=Array.from({length:8},(_,i)=>`<option value="${day+i*864e5}">${i===0?'Today':i===1?'Tomorrow':new Date(day+i*864e5).toLocaleDateString('en-GB',{weekday:'short',day:'numeric',month:'short',timeZone:'UTC'})}</option>`).join('');
  $('td').value=Math.floor(t/864e5)*864e5;$('th').value=d.getUTCHours();$('tm').value=d.getUTCMinutes()-d.getUTCMinutes()%5;
  $('whenmsg').textContent='';setMode(when.mode);$('whendlg').showModal();
};
$('whenform').onsubmit=e=>{
  e.preventDefault();const t=+$('td').value+$('th').value*36e5+$('tm').value*MIN;
  if(mode!=='now'&&t<now()-5*MIN){$('whenmsg').textContent='That time has passed.';return}
  when=mode==='now'?{mode,t:0}:{mode,t:Math.max(t,mode==='leave'?now():t)};
  for(const k in customs)delete customs[k];saveCustoms();picks={};data=null;$('whendlg').close();showWhen();say('');render();refresh();
};
$('whenx').onclick=()=>$('whendlg').close();

/* ---------- Theme and settings ---------- */
$('railcard').checked=railcard;
$('railcard').onchange=e=>{railcard=e.target.checked;store.set('railcard',railcard||null);render()};
const SUN='<svg viewBox="0 0 24 24"><circle cx="12" cy="12" r="4"/><path d="M12 3v1.5m0 15V21M3 12h1.5m15 0H21M5.6 5.6l1.1 1.1m10.6 10.6 1.1 1.1m0-12.8-1.1 1.1M6.7 17.3l-1.1 1.1"/></svg>', MOON='<svg viewBox="0 0 24 24"><path d="M20 14.2A8.3 8.3 0 0 1 9.8 4 8.3 8.3 0 1 0 20 14.2z"/></svg>';
function theme(t){document.documentElement.dataset.theme=t;$('theme').innerHTML=t==='dark'?SUN:MOON;$('theme').setAttribute('aria-label',`Switch to ${t==='dark'?'light':'dark'} mode`);tint()}
/* The browser's own bars take the page colour, which differs by direction */
function tint(){document.querySelector('meta[name=theme-color]').content=getComputedStyle(document.documentElement).getPropertyValue('--bg').trim()}
$('theme').onclick=()=>{const t=document.documentElement.dataset.theme==='dark'?'light':'dark';try{localStorage.setItem('theme',t)}catch{}theme(t)};
matchMedia('(prefers-color-scheme:dark)').addEventListener('change',e=>{let s;try{s=localStorage.getItem('theme')}catch{}if(!s)theme(e.matches?'dark':'light')});
const openKey=()=>{$('key').value=key;$('keymsg').textContent='';$('dlg').showModal()};
$('settings').onclick=$('addkey').onclick=openKey;
$('cancel').onclick=()=>$('dlg').close();
$('keyform').onsubmit=async e=>{e.preventDefault();const k=$('key').value.trim();
  if(!k){key='';keyBad=false;store.set('rdmKey',null);$('keymsg').textContent='Key removed.';refresh();return}
  $('save').disabled=true;$('keymsg').textContent='Testing';
  try{await rdm('GetDepBoardWithDetails/ECR?numRows=1',k);key=k;keyBad=false;store.set('rdmKey',k);$('dlg').close();refresh()}
  catch(x){$('keymsg').textContent=x.status===401||x.status===403?'National Rail rejected this key. Check you subscribed to Live Departure Board.':'Could not reach National Rail. Try again.'}
  finally{$('save').disabled=false}};
$('refresh').onclick=refresh;
$('quick').checked=quick;
$('quick').onchange=e=>{quick=e.target.checked;store.set('quick',quick||null);picks={};render();refresh()};
$('trains').checked=trains;
$('trains').onchange=e=>{trains=e.target.checked;store.set('trains',trains||null);data=null;picks={};for(const k in customs)delete customs[k];saveCustoms();render();refresh()};
$('avoid').checked=avoid;
$('avoid').onchange=e=>{avoid=e.target.checked;store.set('avoid',avoid||null);data=null;picks={};render();refresh()};

theme(document.documentElement.dataset.theme);recall();showOut();showOrigin();showWhen();render();stamp();refresh();
