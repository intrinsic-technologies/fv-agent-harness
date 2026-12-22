import Kernel.Proofs.TrapLandingBuffer
import Kernel.Proofs.RunNmiLeaveReplay
import Kernel.Proofs.ByteFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptReplay InterruptFrame Schedule
open scoped X86.Machine.Hardware X86.Runtime.Syntax Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {s t : BusCpu} {sp fl : Addr} {e : PlatformEnv} {a : PlatformState}

def land (s : BusCpu) (sp fl : Addr) : BusCpu :=
  {s with
    RIP := 0x207070
    Next_IP := BitVec.add (BitVec.add s.RIP 1#64) 1#64
    SS := kss
    CS := kcs
    CPL := 0
    RFLAGS := RunNmi.iretFlags s.RFLAGS fl
    GPR := Vector.set s.GPR (gprIndex 4) sp
    Branch_Taken := true
    oracle := oracleSkip s.oracle 4384
    traceEventsRev := List.replicate 7 ("isa.memory","load") ++ s.traceEventsRev
    Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}
    Repeat_String_RF_Pending := false
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Concurrent_Exception := {s.Concurrent_Exception with valid := false}
    Default_Error_Code := 0
    Committed_To_Task_Switch := false
    Saving_Task_State_During_Task_Switch := false
    CET_Tracker_Updated := false}

omit [Kernel.Proofs.NetworkConfig] in
theorem land_eq (s : BusCpu) (sp fl : Addr) :
    RunNmi.returnKernel (RunNmi.top s) 0x207070 sp fl = land s sp fl := by
  simp only [land,RunNmi.returnKernel,RunNmi.top,Nmi.popState,Nmi.returnLoads,Nmi.unblocked,
    Nmi.prepareReturn,afterReads,dataAccess,afterLinear,afterFetches,beforeFetch,resetStepFields,
    RunNmi.registers,oracleSkip_oracleSkip]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem KernelFrame.frame {m n : Ram} (h : KernelFrame sp fl m)
    (same : Frame (Window 0x121ffd8 40) m n) : KernelFrame sp fl n := by
  refine ⟨h.rip.frame same ?_,h.cs.frame same ?_,h.flags.frame same ?_,
    h.rsp.frame same ?_,h.ss.frame same ?_⟩
  all_goals
    intro i hi
    have small : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Window <;> decide

structure Returning (inst : Bindings) (sp fl : Addr) (s : BusCpu) : Prop where
  armed : letI : Bindings := inst
          IRQ.Armed s
  code : Immutable s.external.ram
  pc : s.RIP = 0x207221
  tables : Tables s
  saved : KernelFrame sp fl s.external.ram
  nt : s.RFLAGS.extractLsb' 14 1 = 0
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation
  cs : s.CS = kcs
  load : DescriptorRead.loaded s.SS 16 0x00cf93000000ffff = kss
  rsp : regRsp s = 0x121ffd8
  ordered : InterruptBuffer.Ordered inst

section
variable [inst : Bindings]

omit [Kernel.Proofs.NetworkConfig] in
theorem returnOp (hc : SlotCore inst s) (saved : KernelFrame sp fl s.external.ram)
    (nt : s.RFLAGS.extractLsb' 14 1 = 0) (vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation)
    (rsp : regRsp s = 0x121ffd8) (o : InterruptBuffer.Ordered inst)
    (body : (Iret_Protected_Or_IA32e_Mode 64 8 0x207070 fl 0x121fff0).run
      (Nmi.popState s) = (.ok (),t)) :
    (Instructions.Operations.IRET 64).run s = (.ok (),t) := by
  have hv := RunNmi.popCore hc
  have head := header (s := Nmi.unblocked s) saved (RunNmi.unblockCore hc) o rsp
  have clear : RFLAGS.NT.run (Nmi.unblocked s) = (.ok 0,Nmi.unblocked s) := by
    rw [← nt]
    rfl
  have priv : (Segment_Selector.RPL.partial (Runtime.InitializedBits.ofValue 8) :
      Walk.Action (BitVec 2)).run (Nmi.popState s) = (.ok 0,Nmi.popState s) := rfl
  unfold Instructions.Operations.IRET
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (show Serialize_Instructions = .ok () from rfl) s)
  spec_bind_with (RunNmi.mode (RunNmi.accessCore hc))
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run s)
  spec_bind_with (Nmi.readNoVmx vmx)
  spec_bind_with (Nmi.unblock s)
  spec_bind_with clear
  spec_bind_with head
  spec_bind_with (RunNmi.fred (RunNmi.accessCore hv))
  spec_bind_with priv
  spec_bind_with (Nmi.readPriv hv.priv)
  refine RunNmi.skipGuard (s := Nmi.popState s) (x := ()) (t := t) rfl ?_
  rw [read_ofValue _ (by decide),pure_bind]
  exact body

omit [Kernel.Proofs.NetworkConfig] in
theorem returnBody (m : SlotCore inst s) (table : Tables s)
    (saved : KernelFrame sp fl s.external.ram) (order : InterruptBuffer.Ordered inst)
    (cs : s.CS = kcs) (load : DescriptorRead.loaded s.SS 16 0x00cf93000000ffff = kss) :
    (Iret_Protected_Or_IA32e_Mode 64 8 0x207070 fl 0x121fff0).run s =
      (.ok (),RunNmi.returnKernel s 0x207070 sp fl) := by
  have h : SlotCore inst (afterLinear s) := m.transfer_eq rfl rfl
  have tail := tail_target (s := afterLinear s) saved h order kcs 0x207070
  have can := RunNmi.canonical_text (ip := 0x207070) s.CR4 (by unfold inText; decide)
  exact RunNmi.iretKernel (RunNmi.accessCore m) m.priv table (by rw [cs]; rfl)
    m.stack load can tail

theorem Returning.operation (h : Returning inst sp fl s) :
    (Instructions.Operations.IRET 64).run (Nmi.prepareReturn s) = (.ok (),land s sp fl) := by
  have hc : SlotCore inst s := h.armed.model
  have pre : SlotCore inst (Nmi.prepareReturn s) := hc.transfer_eq rfl rfl
  have m : SlotCore inst (RunNmi.top s) := RunNmi.popCore pre
  have tab : Tables (Nmi.prepareReturn s) := h.tables.transfer_eq rfl rfl
  have table : Tables (RunNmi.top s) := (Nmi.table_unblock tab).after_reads 3
  refine returnOp pre h.saved h.nt h.vmx h.rsp h.ordered ?_
  rw [← land_eq]
  exact returnBody (s := RunNmi.top s) m table h.saved h.ordered h.cs (by rw [RunNmi.topSS]; exact h.load)

theorem Returning.step (h : Returning inst sp fl s) :
    X86.Machine.step s = some (.next (land s sp fl)) :=
  iret h.armed h.code h.pc h.operation rfl h.armed.ready.repeatClear
    (in64BitMode_of_flatCode64 kcs_flat h.armed.cpu.efer.lma)

def ReadArea (p : Addr) := Region p ∨ Window 0x121ffd8 40 p

theorem Returning.region (h : Returning inst sp fl s) (u : Uart.Bus)
    (trace : List (String × String)) (same : Frame ReadArea s.external.ram u.ram) :
    Returning inst sp fl (RunNmi.alternateInput s u trace) := by
  have hf : Frame Region s.external.ram u.ram := same.mono fun _ hp => .inl hp
  let t := RunNmi.alternateInput s u trace
  have hc : SlotCore inst s := h.armed.model
  have ht : SlotCore inst t := hc.transfer rfl (hf.mono fun _ hp => .inl (.inr (.inl hp)))
  have f := ht.machine.env.features t
  have q := h.armed.ready
  have c := h.armed.cpu
  have tab := h.tables
  exact ⟨⟨⟨c.cs,c.efer,c.cr4,c.debug,c.aet⟩,
    ⟨q.event,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,q.repeatClear,q.msr⟩,⟨f _,f _,f _,f _,f _,f _⟩,ht⟩,
    h.code.frame (hf.mono fun _ hp => .inl (.inl hp)),h.pc,
    ⟨tab.gdtr,tab.idtr,tab.tr,tab.ldtr,tab.installed.frame (hf.mono fun _ hp => .inr (.inl hp))⟩,
    h.saved.frame (same.mono fun _ hp => .inr hp),h.nt,h.vmx,h.cs,h.load,h.rsp,h.ordered⟩

end

theorem Returning.replay (h : Returning (bindAt e a) sp fl (input e a))
    {m : Ram} (st : UInt8) {P : Addr → Prop} (sep : ∀ p, ReadArea p → ¬ P p)
    (same : AgreeOutside P m a.cpu.external) :
    letI : Bindings := bindAt e a
    ∃ u, Uart.instruction {a.cpu with external := m} st = some (.next u) ∧
      Replay P (land (input e a) sp fl) u ⟨m,st,[],[]⟩ := by
  letI : Bindings := bindAt e a
  let b : Uart.Bus := ⟨m,st,[],[]⟩
  have hf : Frame ReadArea a.cpu.external b.ram := fun p hp => same p (sep p hp)
  exact ⟨land {input e a with external := b} sp fl,(h.region b a.cpu.traceEventsRev hf).step,
    leaveReplay (e := e) (a := a) rfl rfl rfl (fun p hp => sep p (.inl hp)) same⟩

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug
