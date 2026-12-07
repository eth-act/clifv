// See action.yml. No dependencies: GITHUB_ENV takes NAME=value lines.
const fs = require('fs');
for (const name of ['ACTIONS_RUNTIME_TOKEN', 'ACTIONS_RESULTS_URL']) {
  const value = process.env[name];
  if (!value) {
    console.log(`::warning::${name} is not set; cross-shard reuse stays off`);
    continue;
  }
  if (name === 'ACTIONS_RUNTIME_TOKEN') console.log(`::add-mask::${value}`);
  fs.appendFileSync(process.env.GITHUB_ENV, `${name}=${value}\n`);
}
