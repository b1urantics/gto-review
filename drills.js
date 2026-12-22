/* The drills screen was removed in version 25. This keeps old drill scores readable so existing backups still restore. */
(function () {
"use strict";
const KEY = "gto-drills";
function blank() { return { v: 1, n: 0, ok: 0, streak: 0, best: 0, seat: {}, kind: {}, miss: {}, recent: [] }; }
function valid(s){
  const num=x=>Number.isSafeInteger(x)&&x>=0, result=x=>x&&num(x.n)&&num(x.ok)&&x.ok<=x.n;
  if(!s || s.v!==1 || !result(s) || !num(s.streak) || !num(s.best) || !Array.isArray(s.recent) || !s.recent.every(x=>x===0||x===1))return false;
  for(const k of ["seat","kind","miss"])if(!s[k]||typeof s[k]!=="object"||Array.isArray(s[k]))return false;
  return [s.seat,s.kind].every(g=>Object.values(g).every(result)) && Object.entries(s.miss).every(([k,x])=>num(x)&&/#\d{1,3}$/.test(k)&&+k.split("#")[1]<169);
}
function load() { try { const s = JSON.parse(localStorage.getItem(KEY) || "null"); if(valid(s)) return Object.assign(blank(), s); } catch (e) { /* fresh start */ } return blank(); }
function save() { try { localStorage.setItem(KEY, JSON.stringify(S)); } catch (e) { window.dispatchEvent(new Event("storagewarning")); } }
let S = load();
window.Drills = { valid, snapshot: () => JSON.parse(JSON.stringify(S)), restore: s => { if (valid(s)) { S = s; save(); } } };
})();
