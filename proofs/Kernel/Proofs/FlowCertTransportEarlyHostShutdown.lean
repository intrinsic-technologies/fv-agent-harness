import Kernel.Proofs.FlowCertTransportEarlyHostCommands
import Kernel.Proofs.FlowCertTransportEarlyShutdown
import Kernel.Proofs.RunGuardAdminAdoption

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open RunGuardCold BootPair KeyHandoff NicExec.AttrReturn
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a : PlatformState} {i j k l t u h n : Nat} {r : Regs}

theorem callerOfflineKept (h : AdminCaller w e sig b i x)
    (hb : Booted pin w e b) (pre : AdminPrefix w e sig b i x)
    (cur : RunMac.Cursor w e sig b i x) (mac : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (Assembly.Slice.AtAdminReport w e sig b) := by
  obtain ⟨p,q,a,k,ret,lo,hi,report,saved⟩ := h.caller
  have plan := offlineTraceKept hb.2.1 hb (cur.beforeTx hb) h.ready
    pc sp h.off report.session.nonzero saved bound
  have logged := planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x) plan (.zero _ _)
    (fun edge step path => ⟨step.logged.1.modelReplay,path.snoc edge step.logged⟩)
  apply (logged.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ s => s.1.relabel (Assembly.Tick.nicShutdown s.1.logged.1))).weaken
  rintro j y ⟨⟨str,out,dev,log⟩,path⟩
  obtain ⟨_,_,_,_,clear,write,rest⟩ := log
  have prefix' := pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ s => s.1
  have silent := mac.beforeReset h.ready.dma clear write rest
  have cursor := NicExec.shutdownCursor cur out.live raw silent
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) h.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  exact ⟨false,⟨⟨p,q,a,k,ret,lo,hi,after,x,_,out⟩,h.files.nic hb.1 out.frame,back,
    str.ready h.strings,prefix'.before,h.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
    NicAdmin.Mac.Continuing.offline cursor dev,cursor.fresh.hist,
    DmaRun.BootDevice.reset hb prefix'.ticks out dev⟩,prefix'.cpu,prefix'.stage⟩

theorem downReportKept (h : HostDown w e sig b x l d t c) (hb : Booted pin w e b)
    (tail : memLoad d.cpu.external 0x62a9e0 16 = 1) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) t c (Assembly.Slice.AtAdminReport w e sig b) := by
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (h.exit.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  exact callerOfflineKept h.caller hb h.toAdminPrefix h.cur h.mac h.exit.pc h.exit.sp
    (by rw [now]; decide)

theorem rejectAttributesKept (h : AdminCaller w e sig b i x)
    (hb : Booted pin w e b) (pre : AdminPrefix w e sig b i x)
    (cur : RunMac.Cursor w e sig b i x) (recover : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x209c19) (sp : x.cpu.GPR[4] = 0x123fd60)
    (zero : x.cpu.GPR[14] = 0) (saved : NicAdmin.Attr.Saved r x.cpu.external)
    (tail : memLoad x.cpu.external 0x62a9e0 16 = 2) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) i x (Assembly.Slice.AtAdminReport w e sig b) := by
  have exit := attrEpilogueKept (sig := sig) (i := i) hb.2.1 h.ready pc sp saved
  have result : x.cpu.GPR[14].setWidth 32 = 0 :=
    (congrArg (fun v : BitVec 64 => v.setWidth 32) zero).trans rfl
  rw [result] at exit
  have down := exit.bind (m := 2) fun {_ _} out => attrDownKept out hb.2.1
  apply (down.plan.map (Q := Kept (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ s => s.relabel (Assembly.Tick.nicGuarded s.logged.1))).bind
  intro j y out
  obtain ⟨recov,cursor,_⟩ := out.silent recover h.ready.dma cur
  have path := out.path.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩
  have fixed : Frame (AdminFixed w) x.cpu.external y.cpu.external :=
    out.frame.mono fun _ hp => (hp.bounds hb.1).1.1
  have caller := h.read path out.ready out.fields fixed
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (out.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  exact callerOfflineKept caller hb (pre.read hb path) cursor recov out.pc out.sp (by rw [now]; decide)

theorem fromAttributesKept (out : HostArmed w e sig b i x j z) (hb : Booted pin w e b)
    (next : ∀ {l d u a}, HostReply w e sig b i x j z l d → d.cpu.GPR[0].setWidth 32 ≠ 0 →
      AttrReply w e sig b x l d u a →
      Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) u a (Assembly.Slice.AtAdminReport w e sig b)) :
    Resume.Plan e sig (Kept (Assembly.Tick w e sig b)) j z (Assembly.Slice.AtAdminReport w e sig b) := by
  apply (hostCommandsKept out hb).bind
  rintro _ _ ⟨_,_,reply,branch⟩
  rcases branch with ⟨_,down⟩ | ⟨ok,attrs⟩
  · exact downReportKept down hb reply.tail
  · exact next reply ok attrs

end Kernel.Proofs.Direct.NetRun.Early
