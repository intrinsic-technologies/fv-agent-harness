import Kernel.Proofs.RunNmiIret
import Kernel.Proofs.RunNmiBuffer
import Kernel.Proofs.NmiLeave

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptFrame Schedule
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {s t : BusCpu} {b : X86.State Ram}

def leave (b : X86.State Ram) (s : BusCpu) : BusCpu :=
  {Nmi.returnedCpu b s with CS := kcs, CPL := 0, RFLAGS := expectedNmiSavedRflags b}

def leaveUser (b : X86.State Ram) (s : BusCpu) : BusCpu :=
  invalidate {Nmi.returnedCpu b s with
    CS := ucs, SS := uss, CPL := 3, RFLAGS := expectedNmiSavedRflags b}

def leaveNull (b : X86.State Ram) (s : BusCpu) : BusCpu :=
  {leave b s with
    SS := nullStack s.SS
    oracle := oracleSkip s.oracle 4048
    traceEventsRev := List.replicate 6 ("isa.memory","load") ++ s.traceEventsRev}

structure Restore (b : X86.State Ram) (s : BusCpu) : Prop where
  tables : Tables s
  saved : Saved b s.external.ram
  flags : s.RFLAGS = clearFlags b.RFLAGS
  vm : b.RFLAGS.extractLsb' 17 1 = 0
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  cs : s.CS = kcs
  can : Canonical s.CR4 b.RIP
  sp : regRsp s = 0x1208fd8

def top (s : BusCpu) := Nmi.popState (Nmi.prepareReturn s)

omit [Kernel.Proofs.NetworkConfig] in
theorem Restore.ready (h : Restore b s) :
    RFLAGS.NT.run (Nmi.unblocked s) = (.ok 0,Nmi.unblocked s) := by
  have clear : s.RFLAGS.extractLsb' 14 1 = 0 := by
    rw [h.flags]
    exact (flags_clear b.RFLAGS).2.2.2.2
  rw [← clear]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Restore.prepare (h : Restore b s) : Restore b (Nmi.prepareReturn s) :=
  ⟨h.tables.transfer_eq rfl rfl,h.saved,h.flags,h.vm,h.vmx,h.cs,h.can,h.sp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Restore.flags_eq (h : Restore b s) :
    iretFlags s.RFLAGS (expectedNmiSavedRflags b) = expectedNmiSavedRflags b := by
  rw [h.flags,restore_flags _ h.vm]

omit [Kernel.Proofs.NetworkConfig] in
theorem kernel_eq (h : Restore b s) :
    returnKernel (top s) b.RIP (regRsp b) (expectedNmiSavedRflags b) = leave b s := by
  simp only [returnKernel,top,Nmi.popState,Nmi.returnLoads,Nmi.unblocked,Nmi.prepareReturn,
    afterReads,dataAccess,afterLinear,afterFetches,beforeFetch,resetStepFields,registers,oracleSkip_oracleSkip,leave,
    Nmi.returnedCpu]
  rw [h.flags_eq]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem user_eq (h : Restore b s) :
    returnUser (top s) b.RIP (regRsp b) (expectedNmiSavedRflags b) = leaveUser b s := by
  simp only [returnUser,top,Nmi.popState,Nmi.returnLoads,Nmi.unblocked,Nmi.prepareReturn,
    afterReads,dataAccess,afterLinear,afterFetches,beforeFetch,resetStepFields,registers,oracleSkip_oracleSkip,leaveUser,
    Nmi.returnedCpu]
  rw [h.flags_eq]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem null_eq (h : Restore b s) :
    registers (afterReads (afterLinear (top s)) 2) kcs (nullStack (top s).SS)
      b.RIP (regRsp b) (expectedNmiSavedRflags b) = leaveNull b s := by
  simp only [top,Nmi.popState,Nmi.unblocked,Nmi.prepareReturn,afterReads,dataAccess,afterLinear,
    afterFetches,beforeFetch,resetStepFields,registers,oracleSkip_oracleSkip,leaveNull,leave,Nmi.returnedCpu]
  rw [h.flags_eq]
  rfl

variable [inst : Bindings]

structure HandlerInput (inst : Bindings) (b : X86.State Ram) (s : BusCpu) : Prop where
  armed : letI : Bindings := inst
          IRQ.Armed s
  code : Immutable s.external.ram
  pc : s.RIP = 0x207290
  restore : Restore b s
  ordered : InterruptBuffer.Ordered inst

structure Returning (inst : Bindings) (b : X86.State Ram) (s : BusCpu) : Prop extends
    HandlerInput inst b s where
  cs : b.CS.selector = 8
  ss : b.SS.selector = 16
  load : DescriptorRead.loaded s.SS 16 0x00cf93000000ffff = kss

structure ReturningUser (inst : Bindings) (b : X86.State Ram) (s : BusCpu) : Prop extends
    HandlerInput inst b s where
  cs : b.CS.selector = 0x2b
  ss : b.SS.selector = 0x23
  load : DescriptorRead.loaded s.SS 0x23 0x00cff3000000ffff = uss
  segments : Segments s

structure ReturningNull (inst : Bindings) (b : X86.State Ram) (s : BusCpu) : Prop extends
    HandlerInput inst b s where
  cs : b.CS.selector = 8
  ss : b.SS.selector = 0

omit [Kernel.Proofs.NetworkConfig] in
theorem accessCore (m : SlotCore inst s) : Access inst s :=
  ⟨m.machine,m.cs,by rw [m.priv]; decide,m.debug,m.mapping.boot,m.mapping.path⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem unblockCore (h : SlotCore inst s) : SlotCore inst (Nmi.unblocked s) :=
  let m := h.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    h.cs,h.code,h.mode,h.rpl,h.priv,h.debug,h.seg,h.mapping,h.stack⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem popCore (h : SlotCore inst s) : SlotCore inst (Nmi.popState s) :=
  Buffer.loadCore (Buffer.loadCore (Buffer.loadCore (unblockCore h)))

omit [Kernel.Proofs.NetworkConfig] in
theorem returnOp (hc : SlotCore inst s) (r : Restore b s) (o : InterruptBuffer.Ordered inst)
    (body : (Iret_Protected_Or_IA32e_Mode 64 b.CS.selector b.RIP (expectedNmiSavedRflags b)
      0x1208ff0).run (Nmi.popState s) = (.ok (),t)) :
    (Instructions.Operations.IRET 64).run s = (.ok (),t) := by
  let z := Nmi.popState s
  have hv := popCore hc
  have head := Buffer.header (s := Nmi.unblocked s) r.saved (unblockCore hc) o r.sp
  have priv : (Segment_Selector.RPL.partial (Runtime.InitializedBits.ofValue b.CS.selector) :
      Walk.Action (BitVec 2)).run z = (.ok (Segment_Selector.RPL b.CS.selector),z) := by
    simp only [Segment_Selector.RPL.partial,readSlice_ofValue]
    rfl
  unfold Instructions.Operations.IRET
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (show Serialize_Instructions = .ok () from rfl) s)
  spec_bind_with (mode (accessCore hc))
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run s)
  spec_bind_with (Nmi.readNoVmx r.vmx)
  spec_bind_with (Nmi.unblock s)
  spec_bind_with r.ready
  spec_bind_with head
  spec_bind_with (fred (accessCore hv))
  spec_bind_with priv
  spec_bind_with (Nmi.readPriv hv.priv)
  refine skipGuard (s := z) (x := ()) (t := t) ?_ ?_
  · change (false and decide (Runtime.Unsigned (Segment_Selector.RPL b.CS.selector) > 0)) = false
    cases decide (Runtime.Unsigned (Segment_Selector.RPL b.CS.selector) > 0) <;> rfl
  rw [read_ofValue _ (by decide),pure_bind]
  exact body

theorem HandlerInput.retire (h : HandlerInput inst b s)
    (branch : t.Branch_Taken = true) (clear : t.Repeat_String_Operation = false)
    (flat : FlatCode64 t.CS) (lma : t.IA32_EFER.LMA = 1)
    (body : (Iret_Protected_Or_IA32e_Mode 64 b.CS.selector b.RIP (expectedNmiSavedRflags b)
      0x1208ff0).run (top s) = (.ok (),t)) :
    X86.Machine.step s = some (.next t) := by
  have hc : SlotCore inst s := h.armed.model
  have pre : SlotCore inst (Nmi.prepareReturn s) := hc.transfer_eq rfl rfl
  exact Buffer.iret h.armed h.code h.pc (returnOp pre h.restore.prepare h.ordered body)
    branch clear (in64BitMode_of_flatCode64 flat lma)

end Kernel.Proofs.Direct.RunNmi
