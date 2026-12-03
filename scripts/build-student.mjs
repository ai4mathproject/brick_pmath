import {copyFile, mkdir, writeFile} from 'node:fs/promises';
import {join} from 'node:path';
import {pathToFileURL} from 'node:url';
import {studentCatalog} from './student-catalog.mjs';

export async function installStudentUI(root, site, levels) {
  const {builtInStep}=await import(pathToFileURL(join(site,'ui/model.js')));
  const catalog=studentCatalog(levels,builtInStep);
  const target=join(site,'student');
  await mkdir(target,{recursive:true});
  await writeFile(join(target,'lessons.json'),JSON.stringify(catalog));
  for(const file of ['start.mjs','app.mjs','view.mjs','boards.mjs','place-value.mjs','routes.mjs','judge.mjs','school.css']) {
    await copyFile(join(root,'student',file),join(target,file));
  }
  await copyFile(join(site,'index.html'),join(site,'studio.html'));
  await copyFile(join(root,'student/index.html'),join(site,'index.html'));
}
