// A long instrumented tactic sequence can exhaust a browser worker's native
// stack even though Lean accepts the same proof without instrumentation. The
// whole uninstrumented proof remains the sole source of its verdict. Observer
// runs below supply only Lean's informational diagnostics at a boundary.
const isStackError=error=>/maximum call stack|stack overflow|调用栈|堆栈溢出/i.test(String(error?.message ?? error));

export function withShortStackTrace(compile, proofDocument) {
  const slowLevels=new WeakSet(), caches=new WeakMap();
  return async function(level, body, steps, traced, params) {
    if (!Array.isArray(steps)) return compile(traced.source,params);
    if (!slowLevels.has(level)) {
      try { return await compile(traced.source,params); }
      catch(error) {
        if (!isStackError(error)) throw error;
        slowLevels.add(level);
      }
    }
    const plain=proofDocument(level,body);
    const verified=await compile(plain.source,params);
    const delta=traced.witnessLine-plain.witnessLine;
    const diagnostics=verified.diagnostics.map(d=>d.line>=plain.witnessLine
      ? {...d,line:d.line+delta,endLine:d.endLine==null?d.endLine:d.endLine+delta} : d);
    // Large pasted scripts retain the authentic verdict; passive exploration
    // has a bounded cost even for a paste of hundreds of individual steps.
    if (steps.length>40) return {...verified,diagnostics};
    let cache=caches.get(level);
    if (!cache) {cache=new Map();caches.set(level,cache);}
    for (let i=0; i<=steps.length; i++) {
      const prefix=steps.slice(0,i);
      const key=prefix.join('\n');
      let notes=cache.get(key);
      if (!notes) {
        // Mark just the state after this uninstrumented prefix. The earlier
        // steps use identical source and receive no extra goal metavariables.
        const probeSteps=[...prefix,'skip'];
        const probe=proofDocument(level,probeSteps.join('\n'),probeSteps,true);
        const mark=probe.firstTraceLine+i,lines=probe.source.split('\n');
        for(let j=0;j<=probeSteps.length;j++) {
          const row=probe.firstTraceLine+j-1;
          lines[row]=j===i?lines[row].replace(/,$/u,''):'';
        }
        let sampled;
        try {sampled=await compile(lines.join('\n'),params);}
        catch(error) {
          // Optional inspection can never turn an invalid proof into a valid
          // one. Preserve the previously checked verdict and omit this state.
          if (error?.name==='AbortError' || params.signal?.aborted) throw error;
          break;
        }
        notes=(sampled?.diagnostics || []).filter(d=>d.line===mark && d.severity==='info');
        if (notes.length) {
          if (cache.size>=120) cache.delete(cache.keys().next().value);
          cache.set(key,notes);
        }
      }
      const dest=traced.firstTraceLine+i;
      diagnostics.push(...notes.map(d=>({...d,line:dest,endLine:dest})));
    }
    return {...verified,diagnostics};
  };
}
