import Kernel.Proofs.RunGuardFreshPick
import Kernel.Proofs.SysCallDup2Typed
import Kernel.Proofs.PrepQuietReadHandoff
import Kernel.Proofs.SysTransitionReadParkReturn
import Kernel.Proofs.ScheduleRunResourceCleanup
import Kernel.Proofs.RoleLoaderResourceQueued

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Fin 16} {j n k l : Nat} {ip : Addr} {u x y : View}

theorem toEntry {nr : Nat} {z : View} (fresh : SysTransition.Fresh i u y)
    (h : SysTransition.Handler y nr 0x200cae x) (mt : Matches x z) :
    Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) u.ram z.ram := by
  apply Frame.trans (m' := y.ram)
  · exact fresh.frame.mono fun _ hq => hq.2
  apply Frame.trans (m' := x.ram)
  · rw [h.mem,SysTransition.pushed,fresh.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    change 0x123ff10 ≤ q.toNat at lo
    change q.toNat < 0x123ff10 + 8 at hi
    exact hq.2.2.1 ⟨by omega,by omega⟩
  · exact mt.mem.mono fun _ hq => hq.1

variable [Kernel.Proofs.NetworkConfig]

theorem readEntry (call : SysTransition.IssuedCall w e sig b j i n ip)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (pre : Span e sig (SysTransition.PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l c)
    (rd : SlotModel.Ready w e c) (kc : SlotModel.KernelState c)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 0 0x200cae x)
    (mt : Matches x (view c)) :
    SlotModel.HighCert.Ready w e c ∧ Trap.Segments c ∧ SysRead.Caller 0x123fee0 0x200cae (view c) ∧
      SysRead.Stack 0x123fee0 ∧ SysRead.Resident c.cpu.external i ∧ SysRead.Files w c.cpu.external ∧
      (view c).regs[7] = Transport.proc KernelLinkMap.pinned i ∧
      Direct.SysTransition.kernelCode c.cpu.CS ∧
      Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) a.cpu.external c.cpu.external := by
  have hw := ent.selected.ready.world
  have fr : Frame (fun q => Inputs q ∧ SysTransition.OutsideCall i q) a.cpu.external c.cpu.external :=
    toEntry fresh hd mt
  have res := src.resources
  have start := BootLayout.resourceIssued res.io res.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨io,dma⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2
    (hist.map fun _ _ _ _ _ s => s.1.kernel)
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have image : UserState.Image c.cpu.external := rd.image ent.selected.image boot
  have rt : FsRun.RuntimeTables w a.cpu.external :=
    res.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rtc : FsRun.RuntimeTables w c.cpu.external :=
    rt.fields (fr.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have entry := (SysRead.AtRead.handler fresh hd).transfer mt
  have ready := HighCert.Ready.ofImage rd image dma
  exact ⟨ready,.inl kc.segments,entry.entry,SysRead.fresh_stack,
    ⟨io.data,image.slots i,io.slots i,rd.present⟩,
    ⟨rtc.boot,io.pool,rtc.files,rtc.balanced,rtc.ends⟩,entry.arg,kc.cs,fr⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh
