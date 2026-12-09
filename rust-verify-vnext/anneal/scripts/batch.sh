#!/bin/bash
# full verification of all units + mutants, sequential, as ann
R=/content/run2.sh
cd /home/ann
for spec in \
  "soa_index/proof/flat_index flat_index" \
  "slot_pool/proof/claim_mask claim_mask" \
  "slot_pool/proof/release_mask release_mask" \
  "slot_pool/proof/release_word release_word" \
  "slot_pool/proof/release_bit release_bit" \
  "mutants/m1_flat_index_rust/proof m1_flat_index_rust" \
  "mutants/m2_flat_index_spec/proof m2_flat_index_spec" \
  "mutants/m3_claim_mask_rust/proof m3_claim_mask_rust" \
  "mutants/m4_release_mask_nopre/proof m4_release_mask_nopre" \
  "mutants/m5_release_word_divzero/proof m5_release_word_divzero" ; do
  set -- $spec
  /content/asuser.sh $R full /home/ann/crate/$1 $2
  echo "== $2: $(tail -1 /home/ann/out/$2.log)"
done
echo BATCH_DONE
