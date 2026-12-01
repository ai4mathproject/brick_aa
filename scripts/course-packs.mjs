// Compile trusted course definitions with the same Wasm compiler that grades the
// learner's proof. Local notation must be replayed after importing a compiled prefix.
import {createHash,randomUUID} from 'node:crypto';
import {execFile} from 'node:child_process';
import {promisify} from 'node:util';
import {cp, mkdir, mkdtemp, readFile, rename, rm, writeFile} from 'node:fs/promises';
import {join} from 'node:path';
import {gunzipSync, gzipSync} from 'node:zlib';
import {tmpdir} from 'node:os';

const run=promisify(execFile);
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');

// A version bump invalidates modules if the Lean wrapper or artifact layout changes.
const packFormat=1;
async function cacheFile(path, data) {
  const temp=path+'.'+randomUUID()+'.tmp';
  try {await writeFile(temp,data);await rename(temp,path);}
  finally {await rm(temp,{force:true});}
}

export async function buildCoursePacks(levels, engine, cacheRoot, out) {
  const sources=new Map();
  for (const l of levels) {
    const prefix=l.packPrelude;
    if (!prefix) continue;
    if (l.prelude !== prefix && !l.prelude.startsWith(prefix+'\n')) throw Error('Invalid prefix for '+l.id);
    if (!sources.has(prefix)) sources.set(prefix,[]);
    sources.get(prefix).push(l.id);
  }
  const scratch=await mkdtemp(join(tmpdir(),'brick-aa-packs-'));
  try {
    const wasm=gunzipSync(await readFile(join(engine,'assets/lean.wasm.gz')));
    const wasmHash=digest(wasm);
    const compiler=join(engine,'scripts/build-packs.mjs');
    const toolsHash=digest(await readFile(compiler));
    const cache=join(cacheRoot,wasmHash+'-'+toolsHash);
    await mkdir(cache,{recursive:true}); await mkdir(out,{recursive:true});
    await cp(join(engine,'assets/lean.js'),join(scratch,'lean.cjs'));
    await writeFile(join(scratch,'lean.wasm'),wasm);
    // Reuse the pinned engine's tracing macro and check the student's parsed
    // tactics before it adds its own observational steps.
    const upstreamTrace=await readFile(join(engine,'runtime/lean/BrickGoalTrace.lean'),'utf8');
    const policy=await readFile(new URL('../course/lean/TeachingPolicy.lean',import.meta.url),'utf8');
    const traceSource=upstreamTrace+'\n'+policy;
    const traceName='BrickGoalTrace';
    await writeFile(join(scratch,traceName+'.lean'),traceSource);
    await run(process.execPath,[compiler,'--compile',scratch,traceName],{maxBuffer:4*1024*1024}).catch(error=>{
      throw Error('Failed to build the course tactic policy\n'+error.stdout+'\n'+error.stderr);
    });
    const traceParts=[],traceEntries=[];let traceOffset=0;
    for(const suffix of ['.olean','.ir','.ir.sig']) {
      const path=traceName+suffix, bytes=await readFile(join(scratch,path));
      traceEntries.push({path,offset:traceOffset,bytes:bytes.length});traceParts.push(bytes);traceOffset+=bytes.length;
    }
    const siteRuntime=join(out,'../runtime');
    await mkdir(join(siteRuntime,'lean'),{recursive:true});
    await writeFile(join(siteRuntime,'lean',traceName+'.lean'),traceSource);
    await writeFile(join(siteRuntime,'trace-module.mjs'),'export const tracePack = '+JSON.stringify({
      entries:traceEntries,gzip:gzipSync(Buffer.concat(traceParts),{level:9}).toString('base64')
    })+';\n');
    async function compile([prefix,levelIds]) {
      const prefixHash=digest(prefix), name='BrickPrefix'+prefixHash.slice(0,16);
      const file=name+'.pack.gz', infoFile=join(cache,name+'.json');
      let info, zip;
      try {
        [info,zip]=await Promise.all([readFile(infoFile,'utf8').then(JSON.parse),readFile(join(cache,file))]);
        if ((info.packFormat ?? 1) !== packFormat || info.compressedHash !== digest(zip) || info.prefixHash !== prefixHash ||
            !Array.isArray(info.entries) || !Array.isArray(info.scope)) info=null;
      } catch (error) { if (error.code !== 'ENOENT' && !(error instanceof SyntaxError)) throw error; }
      if (!info) {
        await writeFile(join(scratch,name+'.lean'),'module\n@[expose] public section\n'+prefix+'\nend\n');
        await run(process.execPath,[compiler,'--compile',scratch,name],{maxBuffer:4*1024*1024}).catch(error=>{
          throw Error('Failed to compile '+levelIds.join(', ')+'\n'+error.stdout+'\n'+error.stderr);
        });
        const parts=[],entries=[]; let offset=0;
        for(const suffix of ['.olean','.ir','.ir.sig']) {
          const path=name+suffix, bytes=await readFile(join(scratch,path));
          parts.push(bytes);entries.push({path,offset,bytes:bytes.length});offset+=bytes.length;
        }
        zip=gzipSync(Buffer.concat(parts),{level:9});
        const scope=prefix.split('\n').filter(line=>/^(?:local |variable |set_option |attribute \[local)/u.test(line) ||
          (line.startsWith('open ') && !line.endsWith(' in')));
        info={packFormat,name,worlds:[],prefixLength:prefix.length,prefixHash,scope:[...new Set(scope)],entries,compressedHash:digest(zip)};
        await cacheFile(join(cache,file),zip); await cacheFile(infoFile,JSON.stringify(info));
      }
      await writeFile(join(out,file),zip);
      return {...info,levelIds};
    }
    const items=[...sources], packs=[];
    for(let i=0;i<items.length;i+=2) packs.push(...await Promise.all(items.slice(i,i+2).map(compile)));
    await writeFile(join(out,'catalog.mjs'),'export const catalog = '+JSON.stringify({wasmHash,packs})+';\n');
    console.log('Prepared '+packs.length+' course packs for '+packs.reduce((n,p)=>n+p.levelIds.length,0)+' levels.');
  } finally { await rm(scratch,{recursive:true,force:true}); }
}
