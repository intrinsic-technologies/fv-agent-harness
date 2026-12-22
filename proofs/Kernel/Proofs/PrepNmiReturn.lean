import Kernel.Proofs.PrepNmiReturnTail
import Kernel.Proofs.PrepNmiDecode
import Kernel.Proofs.PrepNmiEffects

namespace Kernel.Proofs.Direct.PrepNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

open Kernel.Spec.Guarantees.Definitions
open DescriptorRead (kss)

variable {s : Cpu} {early : Bool} {b : X86.State Ram}

structure Restore (early : Bool) (b : X86.State Ram) (s : Cpu) : Prop where
  saved : Saved early b s.external
  cs : b.CS = kcs
  ss : b.SS = kss
  text : inText b.RIP
  flags : clean (expectedNmiSavedRflags b) = s.RFLAGS
  sp : regRsp s = slot early 0

structure Handler (early : Bool) (s : Cpu) : Prop where
  tables : Tables early s
  ss : s.SS = kss
  nt : s.RFLAGS.extractLsb' 14 1 = 0
  vmx : s.VMX_Operation_Mode = .Outside_VMX_Operation

def unblocked (s : Cpu) : Cpu :=
  {s with Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}}

def popState (s : Cpu) := afterReads (unblocked s) 3

def iretResult (b : X86.State Ram) (s : Cpu) := returnBody b (popState s)

theorem Restore.same {t : Cpu} (h : Restore early b s)
    (mem : t.external = s.external) (fl : t.RFLAGS = s.RFLAGS) (sp : regRsp t = regRsp s) :
    Restore early b t := ⟨by rw [mem]; exact h.saved,h.cs,h.ss,h.text,h.flags.trans fl.symm,sp.trans h.sp⟩

theorem readNoVmx (h : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (get : Action Cpu).run s = (.ok {s with VMX_Operation_Mode := .Outside_VMX_Operation},s) := by
  rw [← h]; rfl

theorem table_unblock (h : Tables early s) : Tables early (unblocked s) :=
  ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩

theorem unblock (s : Cpu) :
    (Event_Blocked.setNMI_BLOCKED false).run s = (.ok (),unblocked s) := rfl

theorem ntClear (h : Handler early s) :
    RFLAGS.NT.run (unblocked s) = (.ok 0,unblocked s) := by
  rw [← h.nt]; rfl

theorem iretResult_eq (b : X86.State Ram) (s : Cpu) :
    iretResult b s = {unblocked s with
      RIP := b.RIP
      Branch_Taken := true
      SS := kss
      RFLAGS := expectedNmiSavedRflags b
      GPR := Vector.set s.GPR (gprIndex 4) (regRsp b)
      oracle := oracleSkip s.oracle 2992
      traceEventsRev := List.replicate 7 ("isa.memory","load") ++ s.traceEventsRev} := by
  simp only [iretResult,returnBody,returnRegisters,returnLoads,popState,afterLinear,afterReads,
    dataAccess,oracleSkip_oracleSkip]
  rfl

variable [inst : Bindings]

theorem core_unblock (hc : PrepRam.Core inst s) : PrepRam.Core inst (unblocked s) :=
  let m := hc.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.cs,hc.priv,hc.debug,hc.seg,hc.stack,hc.root,hc.tables⟩

theorem pop_head (hc : PrepRam.Core inst s) (r : Restore early b s) (o : Buffer.Ordered inst) :
    (Iret_Pop_RIP_CS_Flags 64).run (unblocked s) =
      (.ok (b.RIP,(8 : BitVec 16),expectedNmiSavedRflags b,((slot early 24) : Addr)),popState s) := by
  have head := Buffer.header (s := unblocked s) r.saved (stackReady (core_unblock hc) early) o r.sp
  rw [r.cs] at head
  exact head

theorem returnOp (hc : PrepRam.Core inst s) (h : Handler early s) (r : Restore early b s)
    (o : Buffer.Ordered inst) :
    (Instructions.Operations.IRET 64).run s = (.ok (),iretResult b s) := by
  have hu := core_unblock hc
  have hv : PrepRam.Core inst (popState s) :=
    core_afterReads hu 3
  have table : Tables early (popState s) := (table_unblock h.tables).after_reads 3
  unfold Instructions.Operations.IRET
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (show Serialize_Instructions = .ok () from rfl) s)
  spec_bind_with (mode hc)
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run s)
  spec_bind_with (readNoVmx h.vmx)
  spec_bind_with (unblock s)
  spec_bind_with (ntClear h)
  spec_bind_with (pop_head hc r o)
  spec_bind_with (fred hv)
  spec_bind_with (show (Segment_Selector.RPL.partial (Runtime.InitializedBits.ofValue 8) :
    Action (BitVec 2)).run (popState s) = (.ok 0,popState s) from rfl)
  spec_bind_with (readPriv hv.priv)
  spec_bind_rfl
  exact iret_body hv table h.ss r.saved o r.ss r.text r.flags

def leave (b : X86.State Ram) (s : Cpu) := iretResult b (prepareReturn s)

omit inst in
theorem leave_eq (x : Cpu) (s : Cpu) : leave x s = returnedCpu x s := by
  unfold leave
  rw [iretResult_eq]
  simp only [unblocked,prepareReturn,afterFetches,oracleSkip_oracleSkip]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem leave_step (a : IRQ.Armed s) (code : Immutable s.external)
    (pc : s.RIP = 0x207290) (h : Handler early s) (r : Restore early b s)
    (o : Buffer.Ordered inst) :
    X86.Machine.step s = some (.next (returnedCpu b s)) := by
  rw [← leave_eq]
  have pre : Handler early (prepareReturn s) :=
    ⟨h.tables.transfer_eq rfl rfl,h.ss,h.nt,h.vmx⟩
  have before : PrepRam.Core inst (prepareReturn s) :=
    (show PrepRam.Core inst s from a.model).transfer_eq rfl rfl
  refine iret a code pc (returnOp before pre (r.same rfl rfl rfl) o) ?_ ?_ ?_
  all_goals unfold leave; rw [iretResult_eq]
  · exact a.ready.repeatClear
  · exact in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma

end Kernel.Proofs.Direct.PrepNmi
