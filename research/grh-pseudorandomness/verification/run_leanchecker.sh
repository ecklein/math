#!/bin/sh
# Full leanchecker replay. Run from lean/. Each module's own exit code is recorded.
export PATH=$HOME/.elan/bin:$PATH
for m in $(find GRHPseudo -name '*.lean' | sed 's#/#.#g; s#\.lean$##' | sort); do
  lake env leanchecker $m >/dev/null 2>&1; echo "$m: leanchecker exit $?"
done > ../verification/leanchecker.log
for m in $(cat Zeta23/MODULES.txt); do
  lake env leanchecker $m >/dev/null 2>&1; echo "$m: leanchecker exit $?"
done > ../verification/leanchecker-zeta23.log
m=Zeta23.FromPNTPlus.Tactic.LinearCombinationPrime     # vendored tactic file, not in MODULES.txt
lake env leanchecker $m >/dev/null 2>&1; echo "$m: leanchecker exit $?" >> ../verification/leanchecker-zeta23.log
