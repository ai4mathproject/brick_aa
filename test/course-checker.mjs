// Exercise the deployed runtime and pack catalog using the upstream Node worker.
import {cp,mkdir,mkdtemp,rm,symlink} from 'node:fs/promises';
import {join} from 'node:path';
import {tmpdir} from 'node:os';
import {fileURLToPath,pathToFileURL} from 'node:url';
export async function courseChecker(options={}) {
  const env=await mkdtemp(join(tmpdir(),'brick-aa-verifier-'));
  try {
    await mkdir(join(env,'scripts'));
    for(const name of ['assets','runtime','packs','i18n']) await symlink(fileURLToPath(new URL('../dist/'+name,import.meta.url)),join(env,name),'dir');
    for(const name of ['lean-node.mjs','lean-node-worker.mjs']) {
      await cp(fileURLToPath(import.meta.resolve('lean4bricks/scripts/'+name)), join(env,'scripts',name));
    }
    const {createNodeChecker}=await import(pathToFileURL(join(env,'scripts/lean-node.mjs')));
    const kernel=await createNodeChecker(options);
    return {check:kernel.check, async dispose(){try{await kernel.dispose();}finally{await rm(env,{recursive:true,force:true});}}};
  } catch(error){await rm(env,{recursive:true,force:true});throw error;}
}
