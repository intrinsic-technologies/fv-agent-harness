namespace Kernel.Spec

structure KernelLinkMap where
  elfEntryPc            : BitVec 64
  longEntryPc           : BitVec 64
  kernelEntryPc         : BitVec 64
  bootHaltPc            : BitVec 64
  faultHaltPc           : BitVec 64
  nmiIretqPc            : BitVec 64
  loadEndAddr           : BitVec 64
  bssEndAddr            : BitVec 64
  gdtTemplateAddr       : BitVec 64
  bootLayoutReserved    : BitVec 64
  filterCfgAddr         : BitVec 64
  filterReservedZeroAddr : BitVec 64
  tscMhzAddr            : BitVec 64
  bootMbMagicAddr       : BitVec 64
  bootMbInfoAddr        : BitVec 64
  txFilterCallPc        : BitVec 64
  txFilterVerdictPc     : BitVec 64
  txChargeFramePc       : BitVec 64
  txChargeBytePc        : BitVec 64
  txDoorbellPc          : BitVec 64
  rxDoorbellPc          : BitVec 64
  adminDoorbellPc       : BitVec 64
  bootReportEntryPc     : BitVec 64
  uartStatusPollPc      : BitVec 64
  uartStatusPollNextPc  : BitVec 64
  uartTxWritePc         : BitVec 64
  aenqLinkUpStore1Pc     : BitVec 64
  aenqLinkUpStore1NextPc : BitVec 64
  aenqAckWrite1Pc        : BitVec 64
  aenqLinkUpStore2Pc     : BitVec 64
  aenqLinkUpStore2NextPc : BitVec 64
  aenqAckWrite2Pc        : BitVec 64
  aenqSamplePc           : BitVec 64
  aenqSampleNextPc       : BitVec 64
  aenqSampleBranchPc     : BitVec 64
  onlinePublishPc        : BitVec 64
  onlinePublishNextPc    : BitVec 64
  privateIst2ScrubPcs   : List (BitVec 64)
  -- `rxCopyEntryPc` is `copy_to_user`.
  execCloexecPc         : BitVec 64
  blockedRetryPc        : BitVec 64
  rxCopyEntryPc         : BitVec 64
  copyFromUserPc        : BitVec 64
  copyStrFromUserPc     : BitVec 64
  -- `kbuf`, `exec_strbuf`, `path_a` and `path_b`, with sizes in bytes.
  bounceBufAddr         : BitVec 64
  execStrBufAddr        : BitVec 64
  pathBufAAddr          : BitVec 64
  pathBufBAddr          : BitVec 64
  bounceBufSize         : Nat
  execStrBufSize        : Nat
  pathBufSize           : Nat
  -- `metal_nic` is 48 bytes at `0x62a9c0`.
  txFramesCounter       : BitVec 64
  txBytesCounter        : BitVec 64
  adoptedFilterAddr     : BitVec 64
  adoptedMacAddr        : BitVec 64
  nicOnlineFlag         : BitVec 64
  adminCountAddr        : BitVec 64
  rxHeadAddr            : BitVec 64
  currentSlotAddr       : BitVec 64
  procTableBase         : Nat
  procStride            : Nat
  openFileTableBase     : Nat
  openFileStride        : Nat
  pipeTableBase         : Nat
  pipeStride            : Nat
  -- Byte offsets in `struct proc` (`kernel/src/kernel.h`).
  procSavedRdiOff       : Nat
  procSavedRsiOff       : Nat
  procSavedRdxOff       : Nat
  procSavedRaxOff       : Nat
  procStateOff          : Nat
  procPidOff            : Nat
  procUidOff            : Nat
  procNetCapOff         : Nat
  procFsCapOff          : Nat
  procCanForkOff        : Nat
  procFdsOff            : Nat
  deriving DecidableEq, Repr

/-- From `kernel/artifacts/kernel-aws-metal.elf`
(69,456 bytes, SHA-256 `3c0eaee454212870cd2d546ed5dbf65ea7b309798253bc842facb99872192f03`). -/
def KernelLinkMap.pinned : KernelLinkMap where
  elfEntryPc             := 0x200020#64
  longEntryPc            := 0x2001da#64
  kernelEntryPc          := 0x208000#64
  bootHaltPc             := 0x20039c#64
  faultHaltPc            := 0x2074a0#64
  nmiIretqPc             := 0x207290#64
  loadEndAddr            := 0x20d210#64
  bssEndAddr             := 0x62b000#64
  gdtTemplateAddr        := 0x20c240#64
  bootLayoutReserved     := 0x20d1c8#64
  filterCfgAddr          := 0x20c3c0#64
  filterReservedZeroAddr := 0x20d1d8#64
  tscMhzAddr             := 0x20d200#64
  bootMbMagicAddr        := 0x20d208#64
  bootMbInfoAddr         := 0x20d20c#64
  txFilterCallPc         := 0x20951e#64
  txFilterVerdictPc      := 0x209523#64
  txChargeFramePc        := 0x207818#64
  txChargeBytePc         := 0x207822#64
  txDoorbellPc           := 0x20959b#64
  rxDoorbellPc           := 0x20988d#64
  adminDoorbellPc        := 0x209e14#64
  bootReportEntryPc      := 0x20a130#64
  uartStatusPollPc       := 0x20a4a0#64
  uartStatusPollNextPc   := 0x20a4a4#64
  uartTxWritePc          := 0x20a456#64
  aenqLinkUpStore1Pc     := 0x20925e#64
  aenqLinkUpStore1NextPc := 0x209261#64
  aenqAckWrite1Pc        := 0x20927b#64
  aenqLinkUpStore2Pc     := 0x2093a6#64
  aenqLinkUpStore2NextPc := 0x2093a9#64
  aenqAckWrite2Pc        := 0x2093d2#64
  aenqSamplePc           := 0x2093f0#64
  aenqSampleNextPc       := 0x2093f6#64
  aenqSampleBranchPc     := 0x209401#64
  onlinePublishPc        := 0x209407#64
  onlinePublishNextPc    := 0x209411#64
  privateIst2ScrubPcs    := [0x208c49#64, 0x208c55#64, 0x208c61#64, 0x208c6d#64, 0x208c79#64]
  execCloexecPc          := 0x202310#64
  blockedRetryPc         := 0x208280#64
  rxCopyEntryPc          := 0x205b90#64
  copyFromUserPc         := 0x205970#64
  copyStrFromUserPc      := 0x205db0#64
  bounceBufAddr          := 0x629980#64
  execStrBufAddr         := 0x210b20#64
  pathBufAAddr           := 0x629300#64
  pathBufBAddr           := 0x629440#64
  bounceBufSize          := 4096
  execStrBufSize         := 4096
  pathBufSize            := 256
  txFramesCounter        := 0x62a988#64
  txBytesCounter         := 0x62a990#64
  adoptedFilterAddr      := 0x62a9c0#64
  adoptedMacAddr         := 0x62a9c6#64
  nicOnlineFlag          := 0x62a9d8#64
  adminCountAddr         := 0x62a9e0#64
  rxHeadAddr             := 0x62a9e8#64
  currentSlotAddr        := 0x20d1f0#64
  procTableBase          := 0x20d210
  procStride             := 912
  openFileTableBase      := 0x211d60
  openFileStride         := 24
  pipeTableBase          := 0x212960
  pipeStride             := 4120
  procSavedRdiOff        := 584
  procSavedRsiOff        := 592
  procSavedRdxOff        := 600
  procSavedRaxOff        := 624
  procStateOff           := 688
  procPidOff             := 692
  procUidOff             := 700
  procNetCapOff          := 704
  procFsCapOff           := 708
  procCanForkOff         := 712
  procFdsOff             := 776

def KernelLinkMap.isPrivateIst2ScrubPc (lm : KernelLinkMap) (rip : BitVec 64) : Prop :=
  rip ∈ lm.privateIst2ScrubPcs

end Kernel.Spec
