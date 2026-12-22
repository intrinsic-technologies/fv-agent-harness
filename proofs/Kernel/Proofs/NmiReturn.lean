import Kernel.Proofs.NmiReturnTail
import Kernel.Proofs.NmiDecode

namespace Kernel.Proofs.Direct.Nmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

open Kernel.Spec.Guarantees.Definitions DescriptorRead InterruptFrame

variable {s : BusCpu} {b : X86.State Ram}

structure Restore (b : X86.State Ram) (s : BusCpu) : Prop where
  saved : Saved b s.external.ram
  cs : b.CS = kcs
  ss : b.SS = kss
  text : inText b.RIP
  flags : expectedNmiSavedRflags b = s.RFLAGS
  sp : regRsp s = 0x1208fd8

def unblocked (s : BusCpu) : BusCpu :=
  {s with Event_Blocked := {s.Event_Blocked with NMI_BLOCKED := false}}

def popState (s : BusCpu) := afterReads (unblocked s) 3

def iretResult (b : X86.State Ram) (s : BusCpu) := returnBody b (popState s)

theorem Restore.same {t : BusCpu} (h : Restore b s)
    (mem : t.external = s.external) (fl : t.RFLAGS = s.RFLAGS) (sp : regRsp t = regRsp s) :
    Restore b t := ⟨by rw [mem]; exact h.saved,h.cs,h.ss,h.text,h.flags.trans fl.symm,sp.trans h.sp⟩

theorem readNoVmx (h : s.VMX_Operation_Mode = .Outside_VMX_Operation) :
    (get : Walk.Action BusCpu).run s = (.ok {s with VMX_Operation_Mode := .Outside_VMX_Operation},s) := by
  rw [← h]; rfl

theorem table_unblock (h : Tables s) : Tables (unblocked s) :=
  ⟨h.gdtr,h.idtr,h.tr,h.ldtr,h.installed⟩

theorem unblock (s : BusCpu) :
    (Event_Blocked.setNMI_BLOCKED false).run s = (.ok (),unblocked s) := rfl

theorem ntClear (h : Context s) :
    RFLAGS.NT.run (unblocked s) = (.ok 0,unblocked s) := by
  rw [← h.nt]; rfl

theorem iretResult_eq (b : X86.State Ram) (s : BusCpu) :
    iretResult b s = {unblocked s with
      RIP := b.RIP
      Branch_Taken := true
      SS := kss
      GPR := Vector.set s.GPR (gprIndex 4) (regRsp b)
      oracle := oracleSkip s.oracle 2992
      traceEventsRev := List.replicate 7 ("isa.memory","load") ++ s.traceEventsRev} := by
  simp only [iretResult,returnBody,returnRegisters,returnLoads,popState,afterLinear,afterReads,
    dataAccess,oracleSkip_oracleSkip]
  rfl

variable [inst : Bindings]

theorem core_unblock (hc : EntryCore inst s) : EntryCore inst (unblocked s) :=
  let m := hc.machine
  ⟨⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    hc.cs,hc.priv,hc.debug,hc.seg,hc.mapping,hc.stack⟩

theorem pop_head (hc : EntryCore inst s) (r : Restore b s) (o : InterruptBuffer.Ordered inst) :
    (Iret_Pop_RIP_CS_Flags 64).run (unblocked s) =
      (.ok (b.RIP,(8 : BitVec 16),s.RFLAGS,(0x1208ff0 : Addr)),popState s) := by
  have head := InterruptBuffer.header (s := unblocked s) r.saved (core_unblock hc) o r.sp
  rw [r.flags,r.cs] at head
  exact head

theorem returnOp (hc : EntryCore inst s) (h : Context s) (r : Restore b s)
    (o : InterruptBuffer.Ordered inst) :
    (Instructions.Operations.IRET 64).run s = (.ok (),iretResult b s) := by
  have hu := core_unblock hc
  have hv : EntryCore inst (popState s) :=
    after_load (after_load (after_load hu))
  have table : Tables (popState s) := (table_unblock h.tables).after_reads 3
  unfold Instructions.Operations.IRET
  spec_bind_rfl
  spec_bind_with (liftM_run_of_ok (show Serialize_Instructions = .ok () from rfl) s)
  spec_bind_with (InterruptControl.mode hc)
  spec_bind_rfl
  spec_bind_rfl
  spec_bind_with (get_run s)
  spec_bind_with (readNoVmx h.vmx)
  spec_bind_with (unblock s)
  spec_bind_with (ntClear h)
  spec_bind_with (pop_head hc r o)
  spec_bind_with (fred hv)
  spec_bind_with (show (Segment_Selector.RPL.partial (Runtime.InitializedBits.ofValue 8) :
    Walk.Action (BitVec 2)).run (popState s) = (.ok 0,popState s) from rfl)
  spec_bind_with (readPriv hv.priv)
  spec_bind_rfl
  exact iret_body hv table h.ss r.saved o r.ss r.text

def leave (b : X86.State Ram) (s : BusCpu) := iretResult b (prepareReturn s)

variable [Kernel.Proofs.NetworkConfig]

theorem leave_step (kernel : s.CS = kcs) (a : IRQ.Armed s) (code : Immutable s.external.ram)
    (pc : s.RIP = 0x207290) (h : Context s) (r : Restore b s)
    (o : InterruptBuffer.Ordered inst) :
    X86.Machine.step s = some (.next (leave b s)) := by
  have pre : Context (prepareReturn s) := h.transfer rfl (Frame.refl _) h.backed
  have before : EntryCore inst (prepareReturn s) :=
    ((show Core inst s from a.model).entry kernel).transfer_eq rfl rfl
  refine iret a code pc (returnOp before pre (r.same rfl rfl rfl) o) ?_ ?_ ?_
  all_goals unfold leave; rw [iretResult_eq]
  · exact a.ready.repeatClear
  · exact in64BitMode_of_flatCode64 a.cpu.cs a.cpu.efer.lma

end Kernel.Proofs.Direct.Nmi
