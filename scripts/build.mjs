import { execFileSync } from 'node:child_process';
import { cp, mkdir, mkdtemp, readFile, readdir, rename, rm, writeFile } from 'node:fs/promises';
import { join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../', import.meta.url));
const engine = join(root, 'node_modules/lean4bricks');
const scratch = await mkdtemp(join(root, '.build-'));
const site = join(scratch, 'dist');
const output = join(root, 'dist');
const previous = join(scratch, 'previous');

try {
  for (const name of ['course', 'game.json', 'LICENSE']) {
    await cp(join(root, name), join(scratch, name), {recursive:true});
  }
  // The upstream builder accepts a course-local gettext directory. This course
  // already keeps both translations next to each proof.
  await mkdir(join(scratch, 'i18n/courses/data'), {recursive:true});
  execFileSync(process.execPath, [join(engine, 'scripts/build-static.mjs'), '--game', scratch], {stdio:'inherit'});
  await cp(join(root, 'ui/theorem-binders.js'), join(site, 'ui/theorem-binders.js'));
  execFileSync('git', ['apply', '--directory=' + relative(root, site), 'engine/brick_aa.patch'],
    {cwd:root, stdio:'inherit'});

  // All algebra environments compile directly from source. Keep the empty
  // optional-pack manifest so the browser never requests legacy course packs.
  const packs = join(site, 'packs');
  for (const name of await readdir(packs)) await rm(join(packs, name));
  await writeFile(join(packs, 'catalog.mjs'), 'export const catalog = { packs: [] };\n');
  await rm(join(site, 'i18n/courses/README.md'), {force:true});
  await cp(join(root, 'NOTICE.md'), join(site, 'NOTICE.md'));

  const config = JSON.parse(await readFile(join(root, 'game.json'), 'utf8'));
  const html = await readFile(join(site, 'index.html'), 'utf8');
  if (!html.includes('name="lean4bricks-game" content="' + config.id + '"')) {
    throw new Error('The course is missing its isolated progress key.');
  }
  let saved = true;
  try { await rename(output, previous); }
  catch (error) { if (error.code !== 'ENOENT') throw error; saved = false; }
  try { await rename(site, output); }
  catch (error) { if (saved) await rename(previous, output); throw error; }
  console.log('Abstract Algebra site ready in ' + output);
} finally {
  await rm(scratch, {recursive:true, force:true});
}
