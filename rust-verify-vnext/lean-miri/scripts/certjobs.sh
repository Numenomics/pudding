#!/usr/bin/env bash
# Start the two certificate job chains (run from /content).
set -u
cd /content
for pid in $(pgrep -f 'probe.sh certify2'); do kill "$pid"; done
for pid in $(pgrep -f 'bin/native_runner'); do kill "$pid"; done
sleep 2
mkdir -p logs/attempt3
mv logs/*_cert.* logs/attempt3/ 2>/dev/null
rm -f logs/stage4.status
P=/content/bakeoff/scripts/probe2.sh
nohup bash job.sh certA bash -c "
bash $P certone philox_round_cert philox Philox4x32::round
bash $P certone philox_bump_cert philox Philox4x32::bump_key
bash $P certone soa_index_cert soa_arithmetic index
bash $P certone bitmap_index_cert bitmap bitmap_index
bash $P certone float_two_prod_cert double_float DoubleFloat::two_prod
bash $P certone float_two_prod_extreme_cert double_float DoubleFloat::two_prod --cfg extreme
bash $P certone ub_load_cert ub_control load
bash $P certone order_rank_cert order_rank order_rank
bash $P certone square_root_cert square_root square_root_allocation_k
bash $P certone square_root_extreme_cert square_root square_root_allocation_k --cfg extreme
bash $P certone soa_stride_cert soa_arithmetic stride
" > logs/certA.log 2>&1 &
nohup bash job.sh certB bash -c "
bash $P certone pool_write_guard_cert pool write_guard
bash $P certone pool_checkout_cert pool checkout
bash $P certone pool_release_cert pool release
bash $P certone pool_read_guard_cert pool read_guard
bash $P certone pool_threaded_write_guard_cert pool write_guard --cfg threaded
bash $P certone pool_alias_write_guard_cert pool write_guard --cfg alias_ub
bash $P certone philox_block_cert philox Philox4x32::block
" > logs/certB.log 2>&1 &
sleep 2
pgrep -fa 'job.sh cert' | cut -c1-80
