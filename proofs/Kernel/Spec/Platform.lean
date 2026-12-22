import X86.Machine.Step
import X86.Machine.Ram
import X86.Machine.Bindings
import X86.Helpers.Get_Segment_Base
import X86.Helpers.Set_Segment_Base
import Kernel.Spec.Layout
import Kernel.Spec.PacketFilter
import Kernel.Spec.Ena
import Kernel.Spec.Uart

namespace Kernel.Spec.Platform

open X86 X86.Machine X86.Helpers X86.Runtime

abbrev regRax {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[0]
abbrev regRcx {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[1]
abbrev regRdx {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[2]
abbrev regRbx {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[3]
abbrev regRsp {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[4]
abbrev regRbp {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[5]
abbrev regRsi {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[6]
abbrev regRdi {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[7]
abbrev regR15 {σ : Type} (c : X86.State σ) : BitVec 64 := c.GPR[15]

def MSR_IA32_EFER    : Int := 0xC0000080
def MSR_IA32_STAR    : Int := 0xC0000081
def MSR_IA32_LSTAR   : Int := 0xC0000082
def MSR_IA32_FMASK   : Int := 0xC0000084
def MSR_IA32_FS_BASE : Int := 0xC0000100
def MSR_IA32_GS_BASE : Int := 0xC0000101

def isCanonical48 (v : BitVec 64) : Bool :=
  let hi := BitVec.extractLsb' 47 17 v
  hi == 0 || hi == BitVec.allOnes 17

def encodeEfer (e : EFER_Inputs) : BitVec 64 :=
  (BitVec.zeroExtend 64 e.SCE) |||
  ((BitVec.zeroExtend 64 e.LME) <<< 8) |||
  ((BitVec.zeroExtend 64 e.LMA) <<< 10) |||
  ((BitVec.zeroExtend 64 e.NXE) <<< 11)

def decodeEferWrite (cur : EFER_Inputs) (v : BitVec 64) : EFER_Inputs :=
  { SCE := BitVec.extractLsb' 0 1 v
    LME := BitVec.extractLsb' 8 1 v
    LMA := cur.LMA
    NXE := BitVec.extractLsb' 11 1 v }

def isSupportedMsr (addr : Int) : Bool :=
  addr == MSR_IA32_EFER || addr == MSR_IA32_STAR || addr == MSR_IA32_LSTAR ||
  addr == MSR_IA32_FMASK || addr == MSR_IA32_FS_BASE || addr == MSR_IA32_GS_BASE

@[instance_reducible] def msrReadAllowedBinding {σ : Type} : Other_MSR_Read_Allowed.Binding σ where
  call addr := pure (isSupportedMsr addr)

@[instance_reducible] def msrWriteAllowedBinding {σ : Type} : Other_MSR_Write_Allowed.Binding σ where
  call addr val :=
    if addr == MSR_IA32_EFER then
      let v : BitVec 64 := val
      pure ((v &&& ~~~(0x0D01#64)) == 0)
    else if addr == MSR_IA32_STAR || addr == MSR_IA32_FMASK then
      pure true
    else if addr == MSR_IA32_LSTAR || addr == MSR_IA32_FS_BASE || addr == MSR_IA32_GS_BASE then
      pure (isCanonical48 val)
    else
      pure false

@[instance_reducible] def msrReadBinding {σ : Type} : Other_MSR_Read.Binding σ where
  call addr := do
    let s ← get
    if addr == MSR_IA32_EFER then
      pure (encodeEfer s.IA32_EFER)
    else if addr == MSR_IA32_STAR then
      pure s.IA32_STAR
    else if addr == MSR_IA32_LSTAR then
      pure s.IA32_LSTAR
    else if addr == MSR_IA32_FMASK then
      pure s.IA32_FMASK
    else if addr == MSR_IA32_FS_BASE then
      match Get_Segment_Base s.FS with
      | .ok base => pure base
      | .error e => throw e
    else if addr == MSR_IA32_GS_BASE then
      match Get_Segment_Base s.GS with
      | .ok base => pure base
      | .error e => throw e
    else
      throw (.externalFailure s!"unsupported Other_MSR_Read {addr}")

@[instance_reducible] def msrWriteBehaviorBinding {σ : Type} : Other_MSR_Write_Behavior.Binding σ where
  call addr val :=
    if isSupportedMsr addr then pure val
    else throw (.externalFailure s!"unsupported Other_MSR_Write_Behavior {addr}")

@[instance_reducible] def msrCommitBinding {σ : Type} : Other_MSR_Commit.Binding σ where
  call addr val := do
    let s ← get
    if addr == MSR_IA32_EFER then
      set { s with IA32_EFER := decodeEferWrite s.IA32_EFER val }
    else if addr == MSR_IA32_STAR then
      set { s with IA32_STAR := val }
    else if addr == MSR_IA32_LSTAR then
      set { s with IA32_LSTAR := val }
    else if addr == MSR_IA32_FMASK then
      set { s with IA32_FMASK := val }
    else if addr == MSR_IA32_FS_BASE then
      match Set_Segment_Base val s.FS with
      | .ok seg => set { s with FS := seg }
      | .error e => throw e
    else if addr == MSR_IA32_GS_BASE then
      match Set_Segment_Base val s.GS with
      | .ok seg => set { s with GS := seg }
      | .error e => throw e
    else
      throw (.externalFailure s!"unsupported Other_MSR_Commit {addr}")

structure PortWriteEvent where
  port  : UInt16
  width : Nat     -- 1, 2, or 4 bytes
  value : UInt32
  deriving DecidableEq, Repr

structure PortReadEvent where
  port  : UInt16
  width : Nat
  value : UInt32
  deriving DecidableEq, Repr

def encodePortPayload (port : UInt16) (width : Nat) (value : UInt32) : String :=
  s!"{port.toNat}:{width}:{value.toNat}"

def decodePortPayload (msg : String) : Option (UInt16 × Nat × UInt32) :=
  match msg.splitOn ":" with
  | [pStr, wStr, vStr] =>
    match pStr.toNat?, wStr.toNat?, vStr.toNat? with
    | some p, some w, some v => some (UInt16.ofNat p, w, UInt32.ofNat v)
    | _, _, _ => none
  | _ => none

def extractNewPortEvents {α : Type} (channel : String) (mk : UInt16 → Nat → UInt32 → α)
    (prevLen : Nat) (revEvents : List (String × String)) : List α :=
  let newCount := revEvents.length - prevLen
  let newlyAdded := (revEvents.take newCount).reverse
  newlyAdded.filterMap fun (ch, msg) =>
    if ch == channel then
      match decodePortPayload msg with
      | some (p, w, v) => some (mk p w v)
      | none => none
    else
      none

def extractNewPortReads (prevLen : Nat) (revEvents : List (String × String)) : List PortReadEvent :=
  extractNewPortEvents "platform.io_read" PortReadEvent.mk prevLen revEvents

def extractNewPortWrites (prevLen : Nat) (revEvents : List (String × String)) : List PortWriteEvent :=
  extractNewPortEvents "platform.io_write" PortWriteEvent.mk prevLen revEvents

structure StepObs where
  uartWrites    : List Uart.Write          := []
  portReads     : List PortReadEvent       := []
  portWrites    : List PortWriteEvent      := []
  mmioWrites    : List Ena.MmioWriteEvent  := []
  txFrames      : List ByteArray           := []
  rxFrames      : List ByteArray           := []
  deviceJournal : List Ena.DmaWrite        := []
  deriving DecidableEq

def SameOutputs (o₁ o₂ : StepObs) : Prop :=
  o₁.portReads = o₂.portReads ∧ o₁.portWrites = o₂.portWrites ∧
  o₁.mmioWrites = o₂.mmioWrites ∧ o₁.txFrames = o₂.txFrames ∧
  o₁.uartWrites = o₂.uartWrites

def OutputsEmpty (o : StepObs) : Prop :=
  o.portReads = [] ∧ o.portWrites = [] ∧ o.mmioWrites = [] ∧
  o.txFrames = [] ∧ o.uartWrites = []

@[inline] def ramReadByte (ram : Ram) (pa : BitVec 64) : UInt8 :=
  (PhysicalMemory.read ram pa).getD 0

def ramReadU16 (ram : Ram) (pa : BitVec 64) : UInt16 :=
  (ramReadByte ram pa).toUInt16 ||| ((ramReadByte ram (pa + 1)).toUInt16 <<< 8)

def ramReadU32 (ram : Ram) (pa : BitVec 64) : UInt32 :=
  (ramReadByte ram pa).toUInt32 |||
  ((ramReadByte ram (pa + 1)).toUInt32 <<< 8) |||
  ((ramReadByte ram (pa + 2)).toUInt32 <<< 16) |||
  ((ramReadByte ram (pa + 3)).toUInt32 <<< 24)

def ramReadU64 (ram : Ram) (pa : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 (BitVec.ofNat 32 (ramReadU32 ram pa).toNat) |||
  (BitVec.zeroExtend 64 (BitVec.ofNat 32 (ramReadU32 ram (pa + 4)).toNat) <<< 32)

def ramWriteU16 (ram : Ram) (pa : BitVec 64) (v : UInt16) : Ram :=
  let r1 := PhysicalMemory.write ram pa (v &&& 0xFF).toUInt8
  PhysicalMemory.write r1 (pa + 1) ((v >>> 8) &&& 0xFF).toUInt8

def ramWriteU32 (ram : Ram) (pa : BitVec 64) (v : UInt32) : Ram :=
  let r1 := ramWriteU16 ram pa (v &&& 0xFFFF).toUInt16
  ramWriteU16 r1 (pa + 2) ((v >>> 16) &&& 0xFFFF).toUInt16

def ramWriteU64 (ram : Ram) (pa : BitVec 64) (v : BitVec 64) : Ram :=
  let r1 := ramWriteU32 ram pa (UInt32.ofNat (BitVec.extractLsb' 0 32 v).toNat)
  ramWriteU32 r1 (pa + 4) (UInt32.ofNat (BitVec.extractLsb' 32 32 v).toNat)

def ramReadBytes (ram : Ram) (pa : BitVec 64) (len : Nat) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity len
    for i in [0:len] do
      out := out.push (ramReadByte ram (pa + BitVec.ofNat 64 i))
    return out

def ramWriteBytes (ram : Ram) (pa : BitVec 64) (bytes : ByteArray) : Ram :=
  (List.range bytes.size).foldl (init := ram) fun r i =>
    PhysicalMemory.write r (pa + BitVec.ofNat 64 i) (bytes.get! i)

def ramWriteZeros (ram : Ram) (pa : BitVec 64) (len : Nat) : Ram :=
  (List.range len).foldl (init := ram) fun r i =>
    PhysicalMemory.write r (pa + BitVec.ofNat 64 i) 0

def zeroPhysRange (r : Layout.PhysRange) (ram : Ram) : Ram :=
  Nat.fold r.size (fun i _ acc => PhysicalMemory.write acc (r.base + BitVec.ofNat 64 i) 0) ram

structure NicState where
  cfg : Ena.Config
  dev : Ena.Device

structure NicReaction where
  nic        : NicState
  ram        : Ram
  mmioWrites : List Ena.MmioWriteEvent := []
  txFrames   : List ByteArray := []

def NicState.afterInstruction (nic : NicState) (ram : Ram) (input : Ena.Input := {}) : NicReaction :=
  let s := Ena.applyBar0Writes nic.cfg nic.dev ram input
  { nic := ⟨nic.cfg, s.nic⟩, ram := s.ram, mmioWrites := s.mmioWrites, txFrames := s.txFrames }

def NicState.deliverAsyncRx (nic : NicState) (ram : Ram) (rxFrame : Option ByteArray)
    (rxCursor : Nat) (input : Ena.Input := {}) : NicState × Ram × Nat × List ByteArray :=
  let s := Ena.deliverAsyncRx nic.cfg nic.dev ram rxFrame input
  (⟨nic.cfg, s.nic⟩, s.ram, rxCursor + s.rxFrames.length, s.rxFrames)

structure StaticPlatformBindings where
  processor          : X86.Machine.Processor
  memoryType         : X86.Machine.MemoryType.Config
  cacheControl       : X86.Machine.Bindings.CacheControl
  numerical          : {σ : Type} → X86.Machine.Bindings.Numerical σ
  remainderReduction : {σ : Type} → X86.Machine.Bindings.RemainderReduction σ
  fxsave             : {σ : Type} → X86.Machine.Bindings.Fxsave σ
  compareMemory      : {σ : Type} → X86.Machine.Bindings.CompareMemory σ
  stackReturn        : {σ : Type} → X86.Machine.Bindings.StackReturn σ
  daz16              : {σ : Type} → X86.Read_MXCSR_DAZ16.Binding σ
  ftz16              : {σ : Type} → X86.Read_MXCSR_FTZ16.Binding σ

/-- ENA decodes no I/O port, so every `IN` returns open-bus `0xFFFF_FFFF`. -/
@[instance_reducible] def mkStepBindings (sb : StaticPlatformBindings) (tsc : BitVec 64) :
    X86.Machine.Bindings where
  numerical := sb.numerical
  remainderReduction := sb.remainderReduction
  fxsave := sb.fxsave
  compareMemory := sb.compareMemory
  stackReturn := sb.stackReturn
  memoryType := sb.memoryType
  cacheControl := sb.cacheControl
  msrReadAllowedFallback := msrReadAllowedBinding
  msrWriteAllowedFallback := msrWriteAllowedBinding
  msrReadFallback := msrReadBinding
  msrWriteBehaviorFallback := msrWriteBehaviorBinding
  msrCommitFallback := msrCommitBinding
  portRead := {
    call := fun port size => do
      let p := UInt16.ofNat port.toNat
      let width := (size.toNat + 7) / 8
      let rawVal : UInt32 := 0xFFFFFFFF
      let maskedVal := UInt32.ofNat (BitVec.ofNat size.toNat rawVal.toNat).toNat
      traceEvent "platform.io_read" (encodePortPayload p width maskedVal)
      pure (BitVec.ofNat size.toNat rawVal.toNat)
  }
  portWrite := {
    call := fun port size value => do
      let p := UInt16.ofNat port.toNat
      let width := (size.toNat + 7) / 8
      let val := UInt32.ofNat value.toNat
      traceEvent "platform.io_write" (encodePortPayload p width val)
      pure ()
  }
  invalidateAllTranslations := { call := pure () }
  invalidateTranslations := { call := fun _ _ => pure () }
  cacheInvalidate := { call := pure () }
  cacheFlush := { call := fun _ _ => pure () }
  cacheWriteback := { call := fun _ => pure () }
  prefetch := { call := fun _ _ _ _ _ => pure () }
  stringStride := { call := fun _ _ => pure 1 }
  timestamp := { call := pure tsc }
  processor := sb.processor
  daz16 := sb.daz16
  ftz16 := sb.ftz16

structure PlatformState where
  cpu      : X86.State Ram
  nic      : NicState
  stepNum  : Nat := 0
  tsc      : BitVec 64 := 0
  rxCursor : Nat := 0

/-- Matches Intel `CR4.OSFXSR = 1`. -/
@[instance_reducible]
def canonicalFxsaveBindings {σ : Type} : Bindings.Fxsave σ where
  optionalFields := ⟨fun _ _ => pure (Bindings.Fxsave.OptionalFields.encode
    { mxcsr := true, xmm := true })⟩
  alignment := ⟨fun _ _ => pure true⟩
  pageFaultPriority := ⟨fun _ _ _ => pure true⟩
  reservedHeader := ⟨fun _ _ => pure (Bindings.Fxsave.ReservedHeader.encode
    { ftwReservedByte := some 0, fopHigh := 0, fcsHigh := none, fdsHigh := none })⟩
  reservedSlot := ⟨fun _ _ _ => pure ({ padding := none } : Bindings.Fxsave.ReservedSlot).encode⟩
  scheduleDomain := ⟨fun _ _ => pure false⟩
  writeSwap := ⟨fun _ _ _ _ => pure false⟩

def NumericalPureTotalFor (memory : Type) (num : {σ : Type} → Bindings.Numerical σ) : Prop :=
  (∀ (x : BitVec 32), ∃ v, ∀ s : X86.State memory,
    ((num (σ := memory)).reciprocal.call x).run s = .ok v) ∧
  (∀ (x : BitVec 32), ∃ v, ∀ s : X86.State memory,
    ((num (σ := memory)).reciprocalSqrt.call x).run s = .ok v) ∧
  (∀ (x : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).exp2m1.call x).run s) = some (.ok v)) ∧
  (∀ (x : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).sin.call x).run s) = some (.ok v)) ∧
  (∀ (x : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).cos.call x).run s) = some (.ok v)) ∧
  (∀ (x : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).sincos.call x).run s) = some (.ok v)) ∧
  (∀ (x : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).tan.call x).run s) = some (.ok v)) ∧
  (∀ (x y : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).atan2.call x y).run s) = some (.ok v)) ∧
  (∀ (x y : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).mulLog2.call x y).run s) = some (.ok v)) ∧
  (∀ (x y : F80_Type), ∃ v, ∀ s : X86.State memory,
    ExceptT.run (((num (σ := memory)).mulLog2p1.call x y).run s) = some (.ok v))

def NumericalPureTotal (num : {σ : Type} → Bindings.Numerical σ) : Prop :=
  NumericalPureTotalFor Ram num

def StaticPlatformBindings.ValidForLayout (L : Kernel.Spec.Layout.LayoutConfig)
    (sb : StaticPlatformBindings) : Prop :=
  sb.processor.config.Max_Linear_Address = 48 ∧
  L.requiredPhysBits ≤ sb.processor.config.Max_Physical_Address ∧
  sb.processor.config.Max_Physical_Address ≤ 52 ∧
  (∀ (leaf subleaf : BitVec 32) (s : X86.State Ram),
    ∃ v, (sb.processor.cpuidBinding.call leaf subleaf).run s = (.ok v, s)) ∧
  (letI := sb.processor.cpuidBinding (σ := Ram)
   (∀ s : X86.State Ram, (X86.CPUID_FXSR.run s).1 = .ok true) ∧
   (∀ s : X86.State Ram, (X86.CPUID_PAE.run s).1 = .ok true) ∧
   (∀ s : X86.State Ram, (X86.CPUID_SSE.run s).1 = .ok true) ∧
   (∀ s : X86.State Ram, (X86.CPUID_SSE2.run s).1 = .ok true) ∧
   (∀ s : X86.State Ram, (X86.CPUID_TSC.run s).1 = .ok true) ∧
   (∀ s : X86.State Ram, (X86.CPUID_MTRR.run s).1 = .ok true) ∧
   (∀ s : X86.State Ram, (X86.CPUID_PAT.run s).1 = .ok true) ∧
   (∀ s : X86.State Ram, (X86.CPUID_PTTT.run s).1 = .ok false)) ∧
  sb.memoryType = MemoryType.Config.default ∧
  sb.cacheControl = Bindings.CacheControl.unavailable ∧
  (∀ {σ : Type}, sb.fxsave (σ := σ) = canonicalFxsaveBindings) ∧
  (∀ {σ : Type}, sb.stackReturn (σ := σ) = .fixed false false) ∧
  (∀ {σ : Type}, sb.compareMemory (σ := σ) = .fixed false false false) ∧
  (∀ {σ : Type}, sb.remainderReduction (σ := σ) = .fixed 0) ∧
  NumericalPureTotal sb.numerical ∧
  (∀ {σ : Type} (s : X86.State σ) (x : MXCSR_Type),
    (sb.daz16.call x).run s = (.ok x.DAZ, s)) ∧
  (∀ {σ : Type} (s : X86.State σ) (x : MXCSR_Type),
    (sb.ftz16.call x).run s = (.ok x.FTZ, s)) ∧
  1 ≤ sb.processor.config.Cache_Line_Size ∧ sb.processor.config.Cache_Line_Size ≤ 2048 ∧
  32 ≤ sb.processor.config.Max_Physical_Address

def isUnmodeledUserStep (s : X86.State Ram) (res : Option (StepResult Ram)) : Bool :=
  let cpl3 := decide (s.CPL = 3) && (BitVec.extractLsb' 0 2 s.CS.selector == 3#2)
  match res with
  | some (.failed (.externalFailure msg) _) =>
    cpl3 && msg.startsWith "unimplemented feature: "
  | _ => false

/-- Indexed by successful steps. -/
structure TscSchedule where
  ticks   : Nat → Nat
  ordered : ∀ i j : Nat, i ≤ j → ticks i ≤ ticks j

def TscSchedule.sample (t : TscSchedule) (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (t.ticks k)

def TscSchedule.shift (offset : Nat) (t : TscSchedule) : TscSchedule where
  ticks k := t.ticks (offset + k)
  ordered _ _ h := t.ordered _ _ (Nat.add_le_add_left h offset)

def TscSchedule.unitRate : TscSchedule := ⟨id, fun _ _ h => h⟩

structure PlatformEnv where
  staticBindings : StaticPlatformBindings
  isaOracle      : X86.Runtime.Oracle
  rxFrames       : Nat → Option ByteArray
  bootSeed       : ByteArray
  bootEpochSec   : UInt64
  clock          : TscSchedule := TscSchedule.unitRate
  uartStatus     : Nat → UInt8 := fun _ => 0x60
  nicInput       : Nat → Ena.Input := fun _ => {}

def PlatformEnv.shift (offset : Nat) (oracle : X86.Runtime.Oracle) (env : PlatformEnv) :
    PlatformEnv where
  staticBindings := env.staticBindings
  isaOracle      := oracle
  rxFrames       := fun k => env.rxFrames (offset + k)
  bootSeed       := env.bootSeed
  bootEpochSec   := env.bootEpochSec
  clock          := env.clock.shift offset
  uartStatus     := fun k => env.uartStatus (offset + k)
  nicInput       := fun k => env.nicInput (offset + k)

def tscAfter (e : PlatformEnv) (b : PlatformState) (n : Nat) : BitVec 64 :=
  b.tsc + (e.clock.sample (b.stepNum + n) - e.clock.sample b.stepNum)

inductive PlatformStepResult where
  | next (state : PlatformState) (obs : StepObs)
  | halted (state : PlatformState)
  | failed (reason : String) (state : PlatformState)

def cpuStep [X86.Machine.Bindings] (env : PlatformEnv) (b : PlatformState) :
    Option (StepResult Ram) × List Uart.Write :=
  Uart.runCpu b.cpu (env.uartStatus b.stepNum)

def retiredMemory (env : PlatformEnv) (b : PlatformState) : Option Ram :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  let res := (cpuStep env b).1
  match res with
  | some (.next c) => some c.external
  | _ => none

def deviceJournal (env : PlatformEnv) (b : PlatformState) (m : Ram) : List Ena.DmaWrite :=
  Ena.deviceJournal b.nic.cfg b.nic.dev m (env.rxFrames b.stepNum) (env.nicInput b.stepNum)

def scheduledWrites (env : PlatformEnv) (b : PlatformState) : List Ena.DmaWrite :=
  deviceJournal env b b.cpu.external

def retire (env : PlatformEnv) (b : PlatformState) (cpu : X86.State Ram)
    (reads : List PortReadEvent) (writes : List PortWriteEvent) (uart : List Uart.Write) :
    PlatformStepResult :=
  let input := env.nicInput b.stepNum
  let io : NicReaction := b.nic.afterInstruction cpu.external input
  let (nic, ram, cursor, rx) := io.nic.deliverAsyncRx io.ram (env.rxFrames b.stepNum) b.rxCursor input
  .next
    { cpu := { cpu with external := ram }, nic, stepNum := b.stepNum + 1,
      tsc := tscAfter env b 1, rxCursor := cursor }
    { portReads := reads, portWrites := writes, mmioWrites := io.mmioWrites,
      txFrames := io.txFrames, rxFrames := rx, uartWrites := uart,
      deviceJournal := deviceJournal env b cpu.external }

def step (env : PlatformEnv) (b : PlatformState) : PlatformStepResult :=
  letI : X86.Machine.Bindings := mkStepBindings env.staticBindings b.tsc
  let prevTraceLen := b.cpu.traceEventsRev.length
  let (res, uart) := cpuStep env b
  match res with
  | some (.next cpu') =>
    let portReads := extractNewPortReads prevTraceLen cpu'.traceEventsRev
    let portWrites := extractNewPortWrites prevTraceLen cpu'.traceEventsRev
    retire env b cpu' portReads portWrites uart
  | some (.ended true cpu') =>
    .halted { b with cpu := cpu' }
  | some (.ended false cpu') =>
    .failed "executionEnded(false)" { b with cpu := cpu' }
  | some (.failed err cpu') =>
    .failed s!"x86 step failed: {reprStr err}" { b with cpu := cpu' }
  | none =>
    .failed "x86 step returned none (non-termination)" b

end Kernel.Spec.Platform
