#!/bin/bash
export PATH=~/.elan/bin:$PATH
R=~/src/alpoge-anon-claude
for r in $(seq 1 80); do
  echo "=== round $r $(date)" >> ~/work/abcloop.log
  (cd $R && python3 ~/work/modset.py explorer/data/views/AbcInequalityRationals/graph.json.gz projects/11-abc-roth-subspace-class-groups/src ~/work/modset3.json | grep -E "kept modules|restored" >> ~/work/abcloop.log)
  cp -r ~/work/shtuka-abc/src/AbsoluteShtuka /tmp/AS_keep 2>/dev/null
  rm -rf ~/work/shtuka-abc/src/P ~/work/shtuka-abc/src/Q ~/work/shtuka-abc/src/Statements
  (cd $R/projects/11-abc-roth-subspace-class-groups/src && python3 ~/work/mktierb.py . ~/work/shtuka-abc/src ~/work/modset3.json >/dev/null)
  (cd $R && ONLYUP=1 python3 ~/work/strip.py explorer/data/views/AbcInequalityRationals/graph.json.gz ~/work/shtuka-abc/src ~/work/modset3.json >/dev/null)
  rm -f ~/work/shtuka-abc/src/Statements/AbcInequalityRationalsProved.lean
  grep -q "import P.Framework.SubmoduleSystems" ~/work/shtuka-abc/src/P/Framework/GaussianModelRealization/GaussianModels/Closed.lean && sed -i 's/\bcomapSubmoduleSel\b/comapSubmoduleSel_local/g' ~/work/shtuka-abc/src/P/Framework/GaussianModelRealization/GaussianModels/Closed.lean
  python3 ~/work/postfix.py
  cd ~/work/shtuka-abc && lake build AbsoluteShtuka > ~/work/abc-build.log 2>&1
  if tail -3 ~/work/abc-build.log | grep -q "Build completed successfully"; then echo SUCCESS >> ~/work/abcloop.log; break; fi
  out=$(python3 ~/work/restoreiter.py ~/work/abc-build.log ~/work/shtuka-abc/src)
  echo "$out" >> ~/work/abcloop.log
  echo "$out" | grep -q "NOPROGRESS\|BLOCKED" && { echo STOP >> ~/work/abcloop.log; break; }
done
echo DONE >> ~/work/abcloop.log
