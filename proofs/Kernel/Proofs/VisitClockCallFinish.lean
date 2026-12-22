import Kernel.Proofs.VisitClockCallHandler
import Kernel.Proofs.VisitRandomCallFinish

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry Fresh IssuedCall PidStep)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (FreshKeep Replied)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat)
open Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a h c : PlatformState} {j n k l l2 : Nat} {i : Fin 16} {ip q : Addr} {y z : View}
  {J : Addr → UInt8 → Prop}

theorem window_nat : ((0x123fed8 : Addr) - 88).toNat = 0x123fe80 := by decide

theorem stack_nat : (0x123fed8 : Addr).toNat = 0x123fed8 := by decide

theorem low_intact (inp : Inputs q) (lo : q.toNat < 0x123fe80) : intact 0x123fed8 q :=
  ⟨inp,by unfold Window; rw [window_nat]; omega⟩

theorem high_intact (inp : Inputs q) (lo : 0x123ff18 ≤ q.toNat) : intact 0x123fed8 q :=
  ⟨inp,by unfold Window; rw [window_nat]; omega⟩

theorem keep_intact (hq : FreshKeep i q) : intact 0x123fed8 q := by
  obtain ⟨inp,_,reg⟩ := hq
  rcases reg with low | drv | pt
  · exact low_intact inp (by omega)
  · exact low_intact inp (by omega)
  · unfold BootPT.area at pt
    exact high_intact inp (by omega)

theorem records_intact (hq : FsRun.Records q) : intact 0x123fed8 q :=
  low_intact (FsRun.Records.input hq) (by unfold FsRun.Records at hq; omega)

variable [Kernel.Proofs.NetworkConfig]

theorem clockFinish
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (SysTransition.History.Step w e sig) k a l h)
    (rd : SlotModel.Ready w e h) (kp : SlotModel.Kept a h) (dk : SlotModel.DataKept a h)
    (fresh : Fresh i (view a) y)
    (sel : Frame (fun p => Inputs p ∧ ¬ Window (0x123fed8 : Addr).toNat 64 p) y.ram (view h).ram)
    (body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l h l2 c)
    (secure : Span e sig (SlotModel.HighCert.KernelSecure (fun _ => False) J w e sig) l h l2 c)
    (mxB : FxState.ValidMXCSR h.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR)
    (hc : HighCert.Ready w e c) (kc2 : SlotModel.KernelState c)
    (kept2 : SlotModel.Kept h c) (data2 : SlotModel.DataKept h c)
    (pc : z.pc = 0x200cae) (sp : z.regs[4] = 0x123ff20)
    (bx : z.regs[3] = y.regs[3]) (r15 : z.regs[15] = y.regs[15])
    (fr : Frame (intact 0x123fed8) y.ram z.ram)
    (rel : Direct.HighCert.Matches (fun _ => False) z (view c)) :
    Replied w e sig b j i ip l2 c := by
  have hw := ent.selected.ready.world
  have o := ent.origin
  have frYC : Frame (intact 0x123fed8) y.ram c.cpu.external :=
    fr.trans (rel.mem.mono fun _ hq => Direct.HighCert.Support.inputs _ hq.1)
  have frAY : Frame (SysTransition.OutsideCall i) a.cpu.external y.ram := fresh.frame
  have keepAC : Frame (FreshKeep i) a.cpu.external c.cpu.external :=
    (frAY.mono fun _ hq => hq.2.1).trans (frYC.mono fun _ hq => keep_intact hq)
  have tabAC : Frame FsRun.TableBytes a.cpu.external c.cpu.external :=
    (frAY.mono fun _ hq =>
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hq i).trans
      (frYC.mono fun _ hq => records_intact (FsRun.TableBytes.records hq))
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.request.kernel
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rtc : FsRun.RuntimeTables w c.cpu.external :=
    rt.fields tabAC fun p lo hi _ => hc.toReady.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sameAC : FsRun.SameChannels a.cpu.external c.cpu.external :=
    FsRun.TableBytes.channels tabAC
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have backing : Direct.HighCert.Backing h.cpu.external c.cpu.external :=
    secure.fold (fun _ d => Direct.HighCert.Backing h.cpu.external d.cpu.external)
      (fun _ before => before) fun _ _ _ _ prev _ s => fun q hq => s.present q (prev q hq)
  have hy : Frame SlotModel.DwordCompare.Write.layoutByte h.cpu.external y.ram := by
    intro q hq
    have lo : 0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60 := by
      rcases hq with h1 | h1
      · unfold Window at h1; omega
      · unfold Direct.UserMap.layoutArea Window at h1; omega
    exact (sel q ⟨FsRun.Records.input ⟨lo.1,by omega⟩,by unfold Window; rw [stack_nat]; omega⟩).symm
  have lay : Frame SlotModel.DwordCompare.Write.layoutByte h.cpu.external c.cpu.external :=
    hy.trans (frYC.mono fun q hq => by
      have lo : 0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60 := by
        rcases hq with h1 | h1
        · unfold Window at h1; omega
        · unfold Direct.UserMap.layoutArea Window at h1; omega
      exact records_intact ⟨lo.1,by omega⟩)
  have ioC : SlotModel.DwordCompare.Write.Resources c.cpu.external :=
    ioH.keep lay fun q _ hq => backing q hq
  have dmaC : FlowCert.DmaBacked c.cpu.external := fun q hq => backing q (dmaH q hq)
  have lowYC : Frame (fun q => 0x20d000 ≤ q.toNat ∧ q.toNat < 0x211d60) y.ram c.cpu.external :=
    frYC.mono fun _ hq => records_intact ⟨hq.1,by omega⟩
  have words : ∀ t, t < 22 → WordAt c.cpu.external (Schedule.cell (procTF i) t)
      (SlotModel.SysTransition.trapWord (view a).regs t) := by
    intro t ht
    have tf := procTF_nat i
    have hi := i.isLt
    apply (fresh.words t ht).frame lowYC
    intro q hq
    have ck : (Schedule.cell (procTF i) t).toNat = (procTF i).toNat + 8*t :=
      addr_sum _ _ (by omega)
    rw [addr_sum _ _ (by omega)]
    omega
  have stateY : memLoad y.ram (SlotModel.SysTransition.stateCell i) 32 = 1 :=
    SlotModel.FsRecovery.SysClose.fresh_ready o fresh
  have stateC : memLoad (view c).ram (SlotModel.SysTransition.stateCell i) 32 = 1 := by
    have st := SlotModel.SysTransition.state_nat i
    have hi := i.isLt
    exact (lowYC.load ⟨by omega,by omega,fun _ lo hi' => ⟨by omega,by omega⟩⟩).trans stateY
  have rep : SlotModel.SysTransition.Reply i (view c) := by
    refine ⟨rel.pc.trans pc,?_,?_,?_⟩
    · rw [rel.regs]; exact sp
    · rw [rel.regs]; exact bx.trans fresh.bx
    · rw [rel.regs]; exact r15.trans fresh.stride
  have top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2 :=
    (frYC.load (n := 64) ⟨by decide,by decide,fun q lo hi' =>
      high_intact (SlotModel.SysTransition.retInside.2.2 q lo hi')
        (by simp only [BitVec.reduceToNat] at lo; omega)⟩).trans fresh.ret.read
  have memH : UserRun.UserMemory h.cpu.external :=
    SlotModel.KernelChecked.memory steps ent.selected.ready rd kp ent.selected.memory
  have mxH : h.cpu.MXCSR = a.cpu.MXCSR :=
    hist.fold (fun _ d => d.cpu.MXCSR = a.cpu.MXCSR) rfl fun _ _ _ _ prev _ s => s.mxcsr.trans prev
  refine ⟨⟨k,a,pre,ent,?_,(UserRun.TableFrame.block steps).trans
      (SlotModel.HighCert.KernelSecure.tables secure),keepAC,kp.trans kept2,dk.trans data2,
      sameAC,fun v => mxB (by rw [mxH]; exact v),words⟩,rep,top,stateC,
    hc.toReady,kc2,
    SlotModel.HighCert.KernelSecure.memory secure kept2 memH,
    SlotModel.HighCert.KernelSecure.priorBlock secure (ent.conditions.prior.block steps),
    rtc,ioC,dmaC⟩
  exact (hist.map fun _ _ _ _ _ s => .inl (.inr s)).trans body

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys.ClockRow
