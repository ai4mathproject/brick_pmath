// Assemble the native Lean course and its shared Wasm environment in isolation.
// The preview switches only after the new static files and course pack are ready.
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {access, cp, copyFile, mkdir, mkdtemp, readFile, realpath, rename, rm, symlink, writeFile} from 'node:fs/promises';
import {homedir, tmpdir} from 'node:os';
import {join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {gunzipSync, gzipSync} from 'node:zlib';

import {installStudentUI} from './scripts/build-student.mjs';

const root = fileURLToPath(new URL('.', import.meta.url));
const installedEngine = join(root, 'node_modules/lean4bricks');
const run = (cmd,args) => execFileSync(cmd,args,{cwd:root,stdio:'inherit'});
const sha = bytes => createHash('sha256').update(bytes).digest('hex');

async function exists(path) {
  try { await access(path); return true; }
  catch (error) { if (error.code === 'ENOENT') return false; throw error; }
}

async function resolveEngine() {
  const desired = process.env.LEAN4BRICKS_DIR ||
    (await exists(installedEngine) ? installedEngine : join(homedir(),'mycodes/lean4bricks'));
  const engine = await realpath(resolve(desired));
  await access(join(engine,'scripts/export-course.mjs'));
  if (await exists(installedEngine)) {
    if (await realpath(installedEngine) !== engine) {
      throw new Error('Lake 的本地引擎依赖和 LEAN4BRICKS_DIR 指向不同目录。');
    }
  } else {
    await mkdir(join(root,'node_modules'),{recursive:true});
    await symlink(engine,installedEngine,'dir');
  }
  return engine;
}

async function coursePack(engine, site, levels) {
  const common = levels[0].prelude;
  if (!common || levels.some(l=>l.prelude!==common && !l.prelude.startsWith(common+'\n'))) {
    throw new Error('课程的共享 Lean 环境不一致。');
  }
  const scratch = await mkdtemp(join(tmpdir(),'pmath-module-'));
  try {
    const name = 'PMathCourse' + sha(common).slice(0,16);
    const wasm = gunzipSync(await readFile(join(site,'assets/lean.wasm.gz')));
    await writeFile(join(scratch,'lean.wasm'),wasm);
    await copyFile(join(site,'assets/lean.js'),join(scratch,'lean.cjs'));
    await writeFile(join(scratch,name+'.lean'),'module\n@[expose] public section\n'+common+'\nend\n');
    run(process.execPath,[join(engine,'scripts/build-packs.mjs'),'--compile',scratch,name]);
    const buffers=[], entries=[];
    let offset=0;
    for (const extension of ['.olean','.ir','.ir.sig']) {
      const path=name+extension;
      const bytes=await readFile(join(scratch,path));
      entries.push({path,offset,bytes:bytes.length});
      buffers.push(bytes);
      offset+=bytes.length;
    }
    const packed = gzipSync(Buffer.concat(buffers));
    const target = join(site,'packs');
    await rm(target,{recursive:true,force:true});
    await mkdir(target);
    const pack={name,scope:[],worlds:[],levelIds:levels.map(l=>l.id),prefixHash:sha(common),
      prefixLength:common.length,compressedHash:sha(packed),entries};
    await writeFile(join(target,name+'.pack.gz'),packed);
    const catalog = {wasmHash:sha(wasm),packs:[pack]};
    await writeFile(join(target,'catalog.mjs'),'export const catalog = '+JSON.stringify(catalog)+';\n');
    const harness=join(site,'scripts');
    await mkdir(harness);
    for (const file of ['lean-node.mjs','lean-node-worker.mjs']) {
      await copyFile(join(engine,'scripts',file),join(harness,file));
    }
  } finally {
    await rm(scratch,{recursive:true,force:true});
  }
}

if (Number(process.versions.node.split('.')[0])<24) throw new Error('Lean Wasm 课程构建需要 Node.js 24 或更新版本。');
const engine = await resolveEngine();
run(process.execPath,[join(engine,'scripts/export-course.mjs'),root]);
run('python3',[join(root,'生成课程.py')]);
run('lean',[join(root,'全课程参考解.lean')]);
const {levels} = await import('./course/compiled.mjs');
const staging=await mkdtemp(join(root,'.pmath-build-'));
const live=join(root,'dist');
const previous=join(staging,'previous');
try {
  const {id,title} = JSON.parse(await readFile(join(root,'game.json'),'utf8'));
  await writeFile(join(staging,'game.json'),JSON.stringify({id,title}));
  for (const path of ['course','LICENSE','i18n']) await cp(join(root,path),join(staging,path),{recursive:true});
  run(process.execPath,[join(engine,'scripts/build-static.mjs'),'--game',staging]);
  const site=join(staging,'dist');
  await coursePack(engine,site,levels);
  await installStudentUI(root,site,levels);
  const replacing=await exists(live);
  if (replacing) await rename(live,previous);
  try { await rename(site,live); }
  catch (error) { if (replacing) await rename(previous,live); throw error; }
  console.log('本地试玩已生成：'+live);
} finally {
  await rm(staging,{recursive:true,force:true});
}
