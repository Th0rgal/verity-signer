#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
upstream="$PWD/../lean-sphincs/formal"
pin=$(cat refs/lean-sphincs/PIN)
candidate=()
if [[ ${1:-} == --constructive-verifier ]]; then
    upstream="$PWD/../sphincs-constructive/formal"
    pin=fea4f66742b3b7f4a73436d169e38093397ede3f
    candidate=(UpstreamRelease)
    shift
fi
if [[ $(git -C "$upstream" rev-parse HEAD) != "$pin" || -n $(git -C "$upstream" status --porcelain -- .) ]]; then
    echo "Expected clean $upstream at $pin" >&2
    exit 1
fi
echo "Checking $upstream at $pin"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
extra=()
if [[ $# == 1 && $1 == --rv32 ]]; then
    (cd ../lean-native && lake build LeanNative.Semantics.RV32Block LeanNative.Semantics.RV32Spill \
        LeanNative.Semantics.RV32MemoryLocality)
    extra=(RV32Target AcknowledgeValue RV32Preserved RV32Acknowledge RV32Coherent RV32Wipe RV32Dispatch RV32Frame RV32Complete
           RV32FinishFrame RV32Admission RV32CheckedAdmission RV32BoxCall RV32Ticket
           RV32MessageBlock RV32Message RV32Authorized RV32Clear RV32FinishReturn
           RV32RejectEdges RV32Reject RV32KeygenCall RV32Denied RV32Decision
           RV32KeygenFrame RV32KeygenInit RV32AddressEntry RV32CryptoReject
           RV32CryptoFlag RV32SignCall RV32SealCall RV32CryptoReturn
           RV32SealFrame RV32SealRange RV32SealStart RV32SealPrefix RV32SealMiddle
           RV32SealSuffix RV32SealBody RV32Seal RV32Release RV32TreeStore RV32TreeDomain
           RV32CopyBlock RV32AddressCopy RV32AddressFrame RV32AddressSetup RV32AddressFields
           RV32PutWord RV32PutDomain RV32AddressTail RV32Address RV32SeedBlock
           RV32DomainStore RV32DomainValue RV32ShakeEntry RV32KeygenSponge
           RV32BoxSeries RV32ZeroLanes RV32SpongeFrame RV32SpongeSetup RV32Memset RV32SpongeClear
           RV32AbsorbCall RV32ShortAbsorb RV32FirstBlock RV32XorFrame RV32XorSetup
           RV32XorIndex RV32LaneLoad RV32FirstLane RV32LaneValue RV32LaneAdvance
           RV32LaneSweep RV32LaneStep RV32LanePack RV32LaneSlots RV32LaneDispatch RV32StateRead
           RV32InputGate RV32InputSlots RV32RegionRead RV32RegionValue RV32InputDispatch
           RV32SecondGate RV32SecondRead RV32ThirdGate RV32ThirdRead RV32OptionalRead
           RV32FourthGate RV32FifthGate RV32MoreReads RV32FiveBytes RV32InputOffsets
           RV32SixthGate RV32SixthLoad RV32SixthRead RV32Padding
           RV32SeventhGate RV32SeventhLoad RV32EighthGate RV32EighthLoad RV32EightBytes
           RV32PaddingIndex RV32PadHead RV32PadValue RV32PadOffsets RV32PackBlock
           RV32PackWords RV32PackValue RV32LaneXor RV32XorValue RV32LanePointers
           RV32LaneWrite RV32WriteCode RV32WriteShifts RV32WriteStep RV32SplitBytes
           RV32StoreValue RV32WriteLane RV32LaneResume RV32LoopGate RV32LoopSetup
           RV32LoopRegs RV32LoopSlots RV32LoopEntry RV32LoopMask RV32LoopReadStart RV32LoopByte
           RV32LoopReadGate RV32LoopWindow RV32LoopSweep RV32LoopReadRegs RV32LoopReadSlots RV32LoopRead
           RV32LoopRegion RV32LoopZero RV32LoopOutside RV32LoopXor RV32LoopXorValue RV32LoopBounds
           RV32LoopInFirst RV32LoopInMiddle RV32LoopInLast RV32LoopInside RV32LoopLive
           RV32LoopPack RV32LoopPackValue RV32LoopFrame RV32LoopPartial RV32ChainBoundary
           RV32ParentPartial RV32ParentBoundary RV32LoopCombined RV32LoopBack
           RV32LoopNext RV32LoopStores RV32LoopStoreValue RV32LoopWrite RV32Loop
           RV32LoopReturn RV32LaneLink RV32RoundsCall RV32Absorbed RV32RoundsFrame RV32RoundsEntry
           RV32RoundsStack RV32RoundsSetup RV32RoundsGate RV32RoundKeep RV32RoundsSaves RV32RoundState
           RV32RoundBegin RV32RoundsReturn RV32RoundsExit
           RV32RoundsRead RV32RoundsPack RV32RoundsLane RV32PackedWord RV32RoundsWord
           RV32RoundsColumnValue RV32ColumnLayout RV32RoundsColumn
           RV32ByteLayout RV32RoundsByte RV32RoundsBytes RV32RoundsTailRead RV32ThetaEntry
           RV32ThetaBlock RV32ThetaValue RV32ThetaFinish RV32ThetaParity RV32ThetaXor RV32ThetaLane
           RV32ThetaStores RV32ThetaWrite RV32RoundTheta RV32RhoStart RV32RhoIndex
           RV32RhoSwitch RV32RhoCases RV32RhoDefault RV32RhoTable RV32RhoByte
           RV32RhoAdjust RV32RhoFetch RV32RhoLayout RV32RhoPointers RV32RhoMemory RV32RhoSweep
           RV32RhoValues RV32PiIndex RV32PiGate RV32PiBound RV32PiBlock RV32PiInputs
           RV32PiValue RV32PiPointer RV32PiSelect RV32PiRotate
           RV32PiStores RV32PiKeep RV32PiLoop RV32PiFirst RV32PiView RV32PiDispatch
           RV32PiWindow RV32PiChosen RV32PiPacked RV32PiBack RV32PiSave RV32PiAllRotations
           RV32PiTurn RV32PiSweep RV32ReadSlice RV32ChiHead RV32ChiHeadValue RV32ChiValue
           RV32ChiStart RV32ChiHeadStoreCode RV32ChiHeadStores RV32ChiWrite RV32ChiEntry
           RV32ChiIndex RV32ChiLow RV32ChiHigh RV32ChiCurrentCode RV32ChiCurrent
           RV32ChiLeft RV32ChiRight RV32ChiNeighbors RV32ChiMix RV32ChiPrepare
           RV32ChiTailCode RV32ChiTail RV32ChiSave RV32ChiSpills RV32ChiSweep RV32ChiKeep
           RV32IotaLoad RV32IotaSwitch RV32IotaTable RV32IotaCases RV32IotaDefault RV32IotaValue
           RV32IotaStoreCode RV32IotaStores RV32IotaDispatch RV32Iota RV32Permutation
           RV32SqueezeSetup RV32SqueezeRead RV32SqueezeLast RV32SqueezeWindow RV32SqueezeState
           RV32SqueezeEntry RV32SqueezePack RV32SqueezeByte RV32SqueezeTail RV32SqueezeLoop
           RV32SqueezeCycle RV32SqueezePermute RV32SqueezeRestart RV32SqueezeSpace RV32SqueezeFull
           RV32SpongeReturn RV32SpongeScope RV32LeavesCall RV32LeavesFrame RV32LeavesSetup RV32LeavesEntry
           RV32LeafCopyBlock RV32LeafCopy RV32LeafCalls RV32LeafSeed
           RV32LeafPublicCopyCode RV32LeafPublicCopy RV32LeafHashCall RV32LeafRequest
           RV32WotsFrame RV32WotsMode RV32WotsEntry RV32WotsIndex RV32WotsHead
           RV32WotsLoad RV32WotsPointers RV32WotsInvoke RV32WotsSpills RV32WotsWindow
           RV32ChainFrame RV32ChainSetup RV32ChainEntry RV32ChainCall RV32ChainWord RV32ChainHash
           RV32ChainAbsorb RV32ChainResume RV32ChainLoop
           RV32WotsBackHead RV32WotsBackSlots RV32WotsBackRegs RV32WotsBack
           RV32WotsNext RV32WotsExit RV32WotsRepeat RV32WotsGuardHeadCall RV32WotsGuardHead
           RV32WotsGuard RV32WotsGuardStep RV32WotsGuardMemory RV32WotsGuardLoop
           RV32WotsGuardTailCode RV32WotsGuardTail RV32WotsGuardCall
           RV32WotsPutBlock RV32WotsPutEnds RV32WotsPut RV32LeafFinal RV32WotsCycle RV32WotsComplete RV32WholeCall
           RV32WholeState RV32WholeResume RV32WholeRead RV32WholeHead RV32WholeSlots RV32WholeEarly
           RV32WholeLate RV32WholeXor RV32WholeLane RV32WholeStore
           RV32FullEntry RV32FullRead RV32FullLoad RV32FullBounds RV32FullLive RV32FullPack RV32FullFirst
           RV32FullLast RV32FullCombine RV32FullWrite RV32FullNext RV32FullLoop RV32FullReturn RV32FullBlock RV32FullBlocks
           RV32ResidualHead RV32ResidualTail RV32ResidualPack RV32ResidualRead RV32ResidualStore RV32ResidualEntry
           RV32ResidualZero RV32ResidualMask RV32ResidualCombine RV32ResidualLoop RV32ResidualReturn
           RV32LeafSqueeze RV32LeafDigest
           RV32LeavesBack RV32LeavesPop RV32LeafIndex RV32LeavesLoop RV32LevelsFrame RV32KeygenKeep RV32LeavesAll
           RV32LeafAddress RV32LeafExpand RV32LeafValues RV32LeafBody RV32LevelsCall RV32LevelsEntry
           RV32LevelRange RV32LevelsSetup RV32LevelsAddressCall RV32LevelsInvoke RV32ParentSetup
           RV32ParentIndex RV32ParentCopy RV32ParentBack RV32ParentHash RV32ParentSponge RV32ParentBody RV32ParentLoop
           RV32LevelsBack RV32RootCopy RV32LevelsPop RV32LevelsFinish RV32LevelSlots RV32LevelStep RV32LevelsAll
           RV32ExtendCall RV32ExtendRound RV32ExtendPairsBlock RV32ExtendPairs RV32ExtendExit
           RV32ExtendSponge RV32ExtendSeed RV32ExtendStep RV32ExtendAll RV32SignerEntry)
elif (( $# )); then
    echo 'Usage: check_upstream.sh [--constructive-verifier] [--rv32]' >&2
    exit 2
fi
lake build Spec.Fast.Sign Spec.Correct.Lists
if (( ${#candidate[@]} )); then
    lake build Spec.Fast.VerifyDigest
fi
(cd "$upstream" && lake build Scheme.Spec)
deps=$(cd "$upstream" && lake env printenv LEAN_PATH)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir "$build/verification"
export LEAN_PATH="$build:$PWD/.lake/build/lib/lean:$deps"
if (( ${#extra[@]} )); then
    export LEAN_PATH="$LEAN_PATH:$PWD/../lean-native/.lake/build/lib/lean"
fi
for module in Upstream UpstreamShake Oracle ChunkStep Chunks UpstreamWots UpstreamTrees \
              UpstreamIndex UpstreamSign UpstreamKeygen UpstreamVerify Arena UpstreamDevice UpstreamTrace \
              "${candidate[@]}" "${extra[@]}"; do
    source="verification/$module.lean"
    lean -DwarningAsError=true -o "$build/verification/$module.olean" "$source" | tee "$build/report"
    grep -q '^#print axioms ' "$source"
    while read -r root; do
        grep -Fxq -e "'$root' depends on axioms: [propext, Quot.sound]" \
            -e "'$root' depends on axioms: [propext]" \
            -e "'$root' does not depend on any axioms" "$build/report" || exit 1
    done < <(sed -n 's/^#print axioms //p' "$source")
done
if (( ${#extra[@]} )); then
    python3 scripts/validate_rv32_ack.py --bridge
    python3 scripts/check_squeeze_bytes.py
fi
