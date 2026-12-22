import Prelude
import X86.Machine.Step
import X86.UserProcess.CodeImage

set_option autoImplicit false

namespace Kernel.Spec.Machine

open X86 X86.Machine X86.UserProcess X86.Helpers
open X86.Machine.Bindings.PhysicalAccess

def gprIndex (r : BitVec 5) : Fin 32 := ⟨r.toNat, r.isLt⟩

def xmmIndex (r : BitVec 5) : Fin 32 := ⟨r.toNat, r.isLt⟩

def gpr {σ : Type} (s : X86.State σ) (r : BitVec 5) : BitVec 64 :=
  s.GPR[gprIndex r]

def dword {σ : Type} (s : X86.State σ) (r : BitVec 5) : BitVec 32 :=
  (gpr s r).setWidth 32

def stackPtr {σ : Type} (s : X86.State σ) : BitVec 64 :=
  s.GPR[gprIndex 4]

def pushAddr {σ : Type} (s : X86.State σ) : BitVec 64 :=
  stackPtr s - 8

def memByte {σ : Type} [PhysicalMemory σ] (m : σ) (addr : BitVec 64) : UInt8 :=
  (PhysicalMemory.read m addr).getD 0

def memLoad {σ : Type} [PhysicalMemory σ] (m : σ) (addr : BitVec 64) (n : Nat) : BitVec n :=
  (List.range (n / 8)).foldl (fun acc i =>
    acc ||| (BitVec.ofNat n (memByte m (addr + BitVec.ofNat 64 i)).toNat <<< (8 * i))) 0

def memStore {σ : Type} [PhysicalMemory σ] (m : σ) (addr : BitVec 64) {n : Nat} (v : BitVec n) :
    σ :=
  (List.range (n / 8)).foldl (fun m i =>
    PhysicalMemory.write m (addr + BitVec.ofNat 64 i) (UInt8.ofNat (v.toNat >>> (8 * i)))) m

def assembleBytes (size : Int) (count : Nat) (bytes : Nat → UInt8) : BitVec size.toNat :=
  (List.range count).foldl (fun result i =>
    result ||| (BitVec.ofNat size.toNat (bytes i).toNat <<< (8 * i))) 0

def stackTop {σ : Type} [PhysicalMemory σ] (s : X86.State σ) : BitVec 64 :=
  memLoad s.external (stackPtr s) 64

def oracleSkip (o : X86.Runtime.Oracle) (n : Nat) : X86.Runtime.Oracle :=
  { o with position := o.position + n }

def clearStatusFlags (r : BitVec 64) : BitVec 64 := r &&& ~~~0x8D5#64

def clearDirectionFlag (r : BitVec 64) : BitVec 64 := r &&& ~~~0x400#64

def clearResumeFlag {σ : Type} (s : X86.State σ) : X86.State σ :=
  { s with RFLAGS := X86.Runtime.setSlice s.RFLAGS 16 1 0 }

def xmmMerge (v : BitVec 128) (old : BitVec 512) : BitVec 512 :=
  X86.Runtime.setSlice old 0 128 v

def xmmClear (z : BitVec 512) : BitVec 512 := xmmMerge 0 z

def resetStepFields {σ : Type} (s : X86.State σ) : X86.State σ :=
  { s with Branch_Taken := false
           Execution_Debug_Cause := .Debug_No_Exception
           «FRED::Event_Delivery_In_Progress» := false
           Concurrent_Exception := { s.Concurrent_Exception with valid := false }
           Default_Error_Code := 0
           Committed_To_Task_Switch := false
           Saving_Task_State_During_Task_Switch := false
           CET_Tracker_Updated := false }

def beforeFetch {σ : Type} (s : X86.State σ) : X86.State σ :=
  { resetStepFields s with Repeat_String_RF_Pending := false }

def afterFetches {σ : Type} (s : X86.State σ) (k : Nat) : X86.State σ :=
  { s with oracle := oracleSkip s.oracle (464 * k) }

def fixedPart {σ : Type} (s : X86.State σ) : X86.State Unit :=
  { beforeFetch s with
    GPR := Vector.replicate _ 0
    ZMM := s.ZMM.map xmmClear
    RFLAGS := clearDirectionFlag (clearStatusFlags s.RFLAGS)
    RIP := 0
    MXCSR := 0
    FP87 := Vector.replicate _ 0
    FP87_Status := 0
    FP87_Tag_Word := 0
    FP87_Control := 0
    FP87_FIP := 0
    FP87_FCS := 0
    FP87_FDP := 0
    FP87_FDS := 0
    FP87_FOP := 0
    Next_IP := 0
    oracle := {}
    external := ()
    traceEventsRev := [] }

structure FlatCode64 (segment : X86.Helpers.Segment) : Prop where
  is64Bit : ∀ {σ : Type} (s : X86.State σ), s.IA32_EFER.LMA = 1 →
    (Is_64Bit_Code_Segment segment).run s = (.ok true, s)
  linear : ∀ {σ : Type} (s : X86.State σ) (offset : BitVec 64), s.IA32_EFER.LMA = 1 →
    (Compute_Linear_Address segment offset segment).run s = (.ok offset, s)

structure CpuReady {σ : Type} (s : X86.State σ) : Prop where
  cs : FlatCode64 s.CS
  efer : Prelude.EFER.LongModeActive s.IA32_EFER
  cr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4
  debug : Prelude.DR7.BreakpointsDisabled s.DR7
  aet : s.AET_EVENT_CTRL.ENABLE = 0

structure ReadyToStepCore {σ : Type} (s : X86.State σ) : Prop where
  cs : FlatCode64 s.CS
  lma : s.IA32_EFER.LMA = 1
  cr4 : Prelude.CR4.VirtualInterruptsDisabled s.CR4
  debug : Prelude.DR7.BreakpointsDisabled s.DR7
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  event : s.Current_Event = .No_Event
  active : s.Thread_Status = .THREAD_ACTIVE
  sti : s.Event_Blocked.STI_BLOCKING = false
  movss : s.Event_Blocked.MOVSS_BLOCKING = false
  singleStep : s.Debug_Single_Step_Trap_Detected = false
  taskSwitch : s.Debug_Task_Switch_Trap_Detected = false
  breakpoint : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false
  tf : Prelude.RFLAGS.TrapFlagClear s.RFLAGS
  rf : Prelude.RFLAGS.ResumeFlagClear s.RFLAGS

/-- The CPUID feature queries read by the generated x86 instruction decoders. -/
structure DecoderFeatures [Bindings] {σ : Type} (s : X86.State σ) : Prop where
  lzcnt : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_LZCNT_Encoding b
  mmx : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_MMX_Encoding b
  sse : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_SSE_Encoding b
  sse2 : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_SSE2_Encoding b
  cetSS : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CET_SS_Encoding b
  cmpxchg16b : ∃ b, Prelude.ReportsCPUFeature Bindings.processor s CPUID_CMPXCHG16B_Encoding b

structure IdentityAccess (p : Address_Translation) (lin : BitVec 64) (count : Nat) : Prop where
  cpl : 0 ≤ p.translation_cpl ∧ p.translation_cpl ≤ 3
  split : p.is_split_access = true →
    0 < p.translation1.size_in_bytes ∧ p.translation1.size_in_bytes < (count : Int)
  byte : ∀ i, physicalByteAddress p i = lin + BitVec.ofNat 64 i
  writeBack : p.translation1.memory_type = .Memory_Type_Write_Back

class MemoryLayout (σ : Type) [PhysicalMemory σ] where
  limit : Nat
  limit_le : limit ≤ 2 ^ 64
  limit_room : limit + 2 ^ 32 ≤ 2 ^ 64
  CodeByte : σ → BitVec 64 → UInt8 → Prop
  write_present : ∀ (m : σ) (a a' : BitVec 64) (b : UInt8),
    (PhysicalMemory.read m a').isSome → (PhysicalMemory.read (PhysicalMemory.write m a b) a').isSome
  Cell : Type
  cellByte : σ → Cell → Option UInt8
  Touches : σ → (BitVec 64 → Prop) → Cell → Prop
  Grows : σ → σ → Prop
  grows_refl : ∀ m, Grows m m
  grows_trans : ∀ {a b c : σ}, Grows a b → Grows b c → Grows a c
  touches_of_grows : ∀ {m m' : σ}, Grows m m' → ∀ (addresses : BitVec 64 → Prop) (cell : Cell),
    Touches m' addresses cell → Touches m addresses cell
  touches_mono : ∀ {m : σ} {addresses addresses' : BitVec 64 → Prop} {cell : Cell},
    (∀ x, addresses x → addresses' x) → Touches m addresses cell → Touches m addresses' cell
  grows_write : ∀ (m : σ) (a : BitVec 64) (b : UInt8), Grows m (PhysicalMemory.write m a b)
  cellByte_write : ∀ (m : σ) (a : BitVec 64) (b : UInt8) (cell : Cell),
    ¬ Touches m (· = a) cell → cellByte (PhysicalMemory.write m a b) cell = cellByte m cell
  touches_empty : ∀ {m : σ} {cell : Cell}, ¬ Touches m (fun _ => False) cell
  codeByte_of_cells : ∀ {m m' : σ} {a : BitVec 64} {b : UInt8}, Grows m m' →
    (∀ cell, Touches m (· = a) cell → cellByte m' cell = cellByte m cell) →
    CodeByte m a b → CodeByte m' a b

abbrev memoryLimit (σ : Type) [PhysicalMemory σ] [MemoryLayout σ] : Nat :=
  MemoryLayout.limit (σ := σ)

def CodeIn {σ : Type} [PhysicalMemory σ] [MemoryLayout σ] (code : CodeMap) (s : X86.State σ) :
    Prop :=
  ∀ x ∈ code, x.1.toNat < memoryLimit σ ∧ MemoryLayout.CodeByte s.external x.1 x.2

class MemoryModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    extends MemoryLayout σ where
  FetchReady : X86.State σ → Prop
  ModelReady : X86.State σ → Prop
  modelReady_of_fixedPart : ∀ {s t : X86.State σ}, ModelReady s → fixedPart t = fixedPart s →
    t.external = s.external → ModelReady t
  modelReady_fetchReady : ∀ {s : X86.State σ}, ModelReady s → FetchReady (beforeFetch s)
  fetchReady_afterFetches : ∀ {s : X86.State σ}, FetchReady s → ∀ k, FetchReady (afterFetches s k)
  fetchReady_cs : ∀ {s : X86.State σ}, FetchReady s → FlatCode64 s.CS
  fetchReady_lma : ∀ {s : X86.State σ}, FetchReady s → s.IA32_EFER.LMA = 1
  fetchReady_cr0 : ∀ {s : X86.State σ}, FetchReady s → Prelude.CR0.ProtectedModePaging s.CR0
  fetchSegment : ∀ {s : X86.State σ}, FetchReady s → ∃ segment, Null_Segment s.CS = .ok segment
  fetchByte : ∀ (s : X86.State σ) (k : Nat) (ip : BitVec 64) (byte : UInt8), FetchReady s →
    ip.toNat < limit → CodeByte s.external ip byte →
    ∀ segment, Null_Segment s.CS = .ok segment →
    ∃ logical linear physical,
      (Create_Logical_Address segment ip 8).run (afterFetches s k) =
        (.ok logical, afterFetches s (k + 1)) ∧
      (Translate_Logical_To_Linear logical .Normal_Alignment s.CS true).run
          (afterFetches s (k + 1)) =
        (.ok linear, afterFetches s (k + 1)) ∧
      (Translate_Linear_To_Physical.interpreted linear .Memory_Execute).run
          (afterFetches s (k + 1)) =
        (.ok physical, afterFetches s (k + 1)) ∧
      (Physical_Mem_Fetch physical).run (afterFetches s (k + 1)) =
        (.ok byte.toBitVec, afterFetches s (k + 1))

structure ReadyToStep {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] (s : X86.State σ) : Prop where
  cpu : CpuReady s
  ready : Prelude.ExecutionReady s
  features : DecoderFeatures s
  model : MemoryModel.ModelReady s

class DataModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] where
  DataReady : X86.State σ → Prop
  Accessible : Memory_Access_Type → σ → BitVec 64 → Nat → Prop
  dataReady_cs : ∀ {s : X86.State σ}, DataReady s → FlatCode64 s.CS
  dataReady_lma : ∀ {s : X86.State σ}, DataReady s → s.IA32_EFER.LMA = 1
  dataReady_debug : ∀ {s : X86.State σ}, DataReady s → Prelude.DR7.BreakpointsDisabled s.DR7
  dataReady_cpl : ∀ {s : X86.State σ}, DataReady s → 0 ≤ s.CPL ∧ s.CPL ≤ 3
  dataReady_smrr : ∀ {s : X86.State σ}, DataReady s → Prelude.SMRRUnblocked ‹Bindings› s
  dataReady_oracle : ∀ {s : X86.State σ}, DataReady s →
    ∀ o, DataReady { s with oracle := o }
  modelReady_dataReady : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → DataReady s
  dataReady_of_fixedPart : ∀ {s t : X86.State σ}, DataReady s → fixedPart t = fixedPart s →
    t.external = s.external → DataReady t
  modelReady_segments : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → ∀ b : Bool,
    (if b = true then s.SS else s.DS).is_code.isSome ∧
      (if b = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome
  StoreSafe : BitVec 64 → Nat → Prop
  modelReady_memStore : ∀ {s t : X86.State σ} (lin : BitVec 64) {n : Nat} (v : BitVec n),
    MemoryModel.ModelReady s → lin.toNat + n / 8 ≤ MemoryLayout.limit (σ := σ) →
    StoreSafe lin (n / 8) → fixedPart t = fixedPart s → t.external = memStore s.external lin v →
    MemoryModel.ModelReady t
  alignmentOff : ∀ {s : X86.State σ}, DataReady s →
    Is_Alignment_Checking_Enabled.run s = (.ok false, s)
  canonical : ∀ {s : X86.State σ}, DataReady s → ∀ (lin : BitVec 64) (count : Nat), 0 < count →
    lin.toNat + count ≤ MemoryLayout.limit (σ := σ) → ∀ (ignoreLAM : Bool := false),
    (Is_Canonical_Wrt_Paging_Mode lin ((count : Int) * 8) ignoreLAM).run s = (.ok true, s)
  lass : ∀ {s : X86.State σ}, DataReady s → ∀ linear : Address_Translation,
    (Check_LASS_Violation linear).run s = (.ok (), s)
  accessible_present : ∀ {access : Memory_Access_Type} {m : σ} {lin : BitVec 64} {len : Nat},
    Accessible access m lin len →
    ∀ i, i < len → (PhysicalMemory.read m (lin + BitVec.ofNat 64 i)).isSome
  accessible_write : ∀ {access : Memory_Access_Type} {m : σ} {lin : BitVec 64} {len : Nat}
    (a : BitVec 64) (b : UInt8), Accessible access m lin len →
    Accessible access (PhysicalMemory.write m a b) lin len
  read_write_self : ∀ (m : σ) (lin : BitVec 64) (len : Nat) (b : UInt8),
    Accessible .Memory_Write m lin len → lin.toNat + len ≤ MemoryLayout.limit (σ := σ) →
    ∀ i, i < len →
      PhysicalMemory.read (PhysicalMemory.write m (lin + BitVec.ofNat 64 i) b)
        (lin + BitVec.ofNat 64 i) = some b
  read_write_offset : ∀ (m : σ) (a a' : BitVec 64) (b : UInt8), a.toNat % 4096 ≠ a'.toNat % 4096 →
    PhysicalMemory.read (PhysicalMemory.write m a b) a' = PhysicalMemory.read m a'
  translate : ∀ {s : X86.State σ}, DataReady s → ∀ (linear : Address_Translation)
    (access : Memory_Access_Type) (count : Nat), linear.num_bytes = count → 0 < count →
    count ≤ 4096 →
    linear.is_shadow_stack_access = false → linear.is_implicit_supervisor_mode_access = false →
    linear.translation_cpl = s.CPL →
    linear.linear_address.toNat + count ≤ MemoryLayout.limit (σ := σ) →
    Accessible access s.external linear.linear_address count →
    ∃ p, (Translate_Linear_To_Physical.interpreted linear access).run s = (.ok p, s) ∧
      IdentityAccess p linear.linear_address count

structure DataReadable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (s : X86.State σ) (addr : BitVec 64) (len : Nat) : Prop where
  low : addr.toNat + len ≤ memoryLimit σ
  mem : DataModel.Accessible .Memory_Read s.external addr len

structure DataWritable {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] (s : X86.State σ) (addr : BitVec 64) (len : Nat) : Prop where
  low : addr.toNat + len ≤ memoryLimit σ
  mem : DataModel.Accessible .Memory_Write s.external addr len
  safe : DataModel.StoreSafe (σ := σ) addr len

class StackModel (σ : Type) [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] [DataModel σ] : Prop where
  modelReady_stack : ∀ {s : X86.State σ}, MemoryModel.ModelReady s → s.SS.is_stack = some true
  dataReady_cet : ∀ {s : X86.State σ}, DataModel.DataReady s →
    Prelude.CR4.ControlFlowEnforcementDisabled s.CR4
  translateStack : ∀ {s : X86.State σ}, DataModel.DataReady s → ∀ (linear : Address_Translation)
    (count : Nat), linear.num_bytes = count → 0 < count → count ≤ 4096 →
    linear.is_shadow_stack_access = false → linear.is_implicit_supervisor_mode_access = false →
    linear.translation_cpl = X86.Runtime.Unsigned (Segment_Selector.RPL s.CS.selector) →
    linear.linear_address.toNat + count ≤ MemoryLayout.limit (σ := σ) →
    DataModel.Accessible .Memory_Write s.external linear.linear_address count →
    ∃ p, (Translate_Linear_To_Physical.interpreted linear .Memory_Write).run s = (.ok p, s) ∧
      IdentityAccess p linear.linear_address count

def stepTo {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ]
    (s t : X86.State σ) : Prop :=
  X86.Machine.step s translation events = some (.next t)

inductive Steps {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ] :
    X86.State σ → X86.State σ → Nat → Prop where
  | zero (s : X86.State σ) : Steps s s 0
  | succ {s t u : X86.State σ} {n : Nat} : stepTo s t → Steps t u n → Steps s u (n + 1)

inductive Disp where
  | none
  | d8 (v : BitVec 8)
  | d32 (v : BitVec 32)
  deriving DecidableEq

def Disp.value : Disp → BitVec 64
  | .none => 0
  | .d8 v => v.signExtend 64
  | .d32 v => v.signExtend 64

inductive AddrMode where
  | base (b : BitVec 4) (disp : Disp)
  | sib (b : BitVec 4) (index : Option (BitVec 4)) (scale : BitVec 2) (disp : Disp)
  | rip (disp : BitVec 32)
  | abs (index : Option (BitVec 4)) (scale : BitVec 2) (disp : BitVec 32)
  deriving DecidableEq

def reg64 {σ : Type} (r : BitVec 4) (s : X86.State σ) : BitVec 64 :=
  gpr s (r.setWidth 5)

def AddrMode.addr {σ : Type} (am : AddrMode) (s : X86.State σ) (next : BitVec 64) : BitVec 64 :=
  match am with
  | .base b d => reg64 b s + d.value
  | .sib b none _ d => reg64 b s + d.value
  | .sib b (some i) sc d => reg64 b s + (reg64 i s <<< sc.toNat) + d.value
  | .rip d => next + d.signExtend 64
  | .abs none _ d => d.signExtend 64
  | .abs (some i) sc d => (reg64 i s <<< sc.toNat) + d.signExtend 64

end Kernel.Spec.Machine
