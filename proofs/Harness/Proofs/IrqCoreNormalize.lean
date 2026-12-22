import Harness.Proofs.IrqCoreMonitor
import Harness.Proofs.IrqCoreRF

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86Proofs X86 X86.Machine X86.Helpers Kernel.Spec Kernel.Spec.Platform
open Harness.Spec.Runtime Kernel.Spec.Guarantees Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution

variable {s t : RamState} {r : KernelRun} {i j : Nat}

theorem NmiBurst.nmiBlocked (h : NmiBurst r i j) :
    (r.state j).cpu.Event_Blocked.NMI_BLOCKED = (r.state i).cpu.Event_Blocked.NMI_BLOCKED := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact ih.trans (a.clear.trans a.delivered.1.symm)

namespace Irq

def residual (s : RamState) : X86.State Unit :=
  { (default : X86.State Unit) with
    Concurrent_Exception := {s.Concurrent_Exception with valid := false}
    DS := s.DS
    Debug_Breakpoint_Trap_Detected := s.Debug_Breakpoint_Trap_Detected
    Debug_Breakpoints_Matched := s.Debug_Breakpoints_Matched
    Debug_Bus_Lock_Trap_Detected := s.Debug_Bus_Lock_Trap_Detected
    Debug_Single_Step_Trap_Detected := s.Debug_Single_Step_Trap_Detected
    Debug_Task_Switch_Trap_Detected := s.Debug_Task_Switch_Trap_Detected
    Double_Fault_Contributory_Exception := s.Double_Fault_Contributory_Exception
    ES := s.ES
    Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}
    FS := s.FS
    GS := s.GS
    «MSRLIST::In_Process» := s.«MSRLIST::In_Process»
    Repeat_String_Operation := s.Repeat_String_Operation
    SS := {s.SS with selector := 0}
    Thread_Status := s.Thread_Status
    SSP := s.SSP
    IA32_PL3_SSP := s.IA32_PL3_SSP
    IA32_S_CET := s.IA32_S_CET
    IA32_U_CET := s.IA32_U_CET
    diagnostics := s.diagnostics
    IA32_DEBUGCTL := s.IA32_DEBUGCTL }

def restored (s : RamState) : X86.State Unit :=
  let c := irqControls s
  {c with
    CS := {c.CS with selector := s.CS.selector}
    SS := {c.SS with selector := s.SS.selector}
    Event_Blocked := {c.Event_Blocked with NMI_BLOCKED := s.Event_Blocked.NMI_BLOCKED}
    CPL := s.CPL
    RIP := s.RIP
    GPR := s.GPR
    RFLAGS := BitVec.and s.RFLAGS (~~~RF_MASK)
    ZMM := s.ZMM
    K := s.K
    MXCSR := s.MXCSR
    FP87 := s.FP87
    FP87_Control := s.FP87_Control
    FP87_FCS := s.FP87_FCS
    FP87_FDP := s.FP87_FDP
    FP87_FDS := s.FP87_FDS
    FP87_FIP := s.FP87_FIP
    FP87_FOP := s.FP87_FOP
    FP87_Status := s.FP87_Status
    FP87_Tag_Word := s.FP87_Tag_Word
    CR0 := s.CR0
    CR2 := s.CR2
    CR3 := s.CR3
    CR4 := s.CR4
    DR6 := s.DR6
    DR7 := s.DR7
    TR := s.TR
    LDTR := s.LDTR}

theorem restored_eq (h : ResumesAs s t) (control : irqControls t = irqControls s)
    (nmi : t.Event_Blocked.NMI_BLOCKED = s.Event_Blocked.NMI_BLOCKED) :
    restored t = restored s := by
  rcases h with ⟨cpl,rip,gpr,flags,⟨zmm,k,mx,f,fc,fs,ft,fcs,fds,fip,fdp,fop⟩,cr2,dr6,cs,ss,
    _,_,cr0,cr3,cr4,_,_,_,_,_,_,_,tr,ldtr,dr7⟩
  simp only [restored,control,nmi,cpl,rip,gpr,flags,zmm,k,mx,f,fc,fs,ft,fcs,fds,fip,fdp,
    fop,cr2,dr6,cs,ss,cr0,cr3,cr4,tr,ldtr,dr7]

def assemble (c d : X86.State Unit) (t : RamState) : RamState :=
  { c with
    CS := t.CS
    Current_Event := t.Current_Event
    Interrupt_Vector := t.Interrupt_Vector
    Next_IP := t.Next_IP
    external := t.external
    oracle := t.oracle
    traceEventsRev := t.traceEventsRev
    «Monitor::Address» := t.«Monitor::Address»
    «Monitor::Is_Armed» := t.«Monitor::Is_Armed»
    «Monitor::Is_User_Monitor» := t.«Monitor::Is_User_Monitor»
    Concurrent_Exception := d.Concurrent_Exception
    DS := d.DS
    Debug_Breakpoint_Trap_Detected := d.Debug_Breakpoint_Trap_Detected
    Debug_Breakpoints_Matched := d.Debug_Breakpoints_Matched
    Debug_Bus_Lock_Trap_Detected := d.Debug_Bus_Lock_Trap_Detected
    Debug_Single_Step_Trap_Detected := d.Debug_Single_Step_Trap_Detected
    Debug_Task_Switch_Trap_Detected := d.Debug_Task_Switch_Trap_Detected
    Double_Fault_Contributory_Exception := d.Double_Fault_Contributory_Exception
    ES := d.ES
    Event_Blocked := {d.Event_Blocked with NMI_BLOCKED := c.Event_Blocked.NMI_BLOCKED}
    FS := d.FS
    GS := d.GS
    «MSRLIST::In_Process» := d.«MSRLIST::In_Process»
    Repeat_String_Operation := d.Repeat_String_Operation
    SS := {d.SS with selector := c.SS.selector}
    Thread_Status := d.Thread_Status
    SSP := d.SSP
    IA32_PL3_SSP := d.IA32_PL3_SSP
    IA32_S_CET := d.IA32_S_CET
    IA32_U_CET := d.IA32_U_CET
    diagnostics := d.diagnostics
    IA32_DEBUGCTL := d.IA32_DEBUGCTL
    Branch_Taken := false
    CET_Tracker_Updated := false
    Committed_To_Task_Switch := false
    Default_Error_Code := 0
    Execution_Debug_Cause := .Debug_No_Exception
    «FRED::Event_Delivery_In_Progress» := false
    Repeat_String_RF_Pending := false
    Saving_Task_State_During_Task_Switch := false }

end Irq

open Irq

theorem NmiBurst.restored (h : NmiBurst r i j) (o : ScheduledKernel r) :
    Irq.restored (r.state j).cpu = Irq.restored (r.state i).cpu :=
  restored_eq h.resumes (h.controls o) h.nmiBlocked

end JobChannel.HTTPS.Agent.Low
