#!/bin/bash
R=/content/run2.sh
for n in m1_flat_index_rust m2_flat_index_spec m3_claim_mask_rust m4_release_mask_nopre; do
  /content/asuser.sh $R full /home/ann/crate/mutants/$n/proof $n
  echo "== $n: $(tail -1 /home/ann/out/$n.log)"
done
echo BATCH2_DONE
