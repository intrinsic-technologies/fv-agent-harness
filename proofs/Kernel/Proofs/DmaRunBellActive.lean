import Kernel.Proofs.DmaRunDoorbell
import Kernel.Proofs.RunServicePause

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunService (Active Held Reading Replayed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {next : Addr} {off : Nat} {src : BitVec 3}
  {live : List RxCompletion} {c : RxCompletion}

theorem Bell.teardown {cmd : DestroyCommand} (run : Bell w e sig 0x209e16 Reg.aqDb 0 k x j y)
    (a : Active e sig b h live k x) (pre : Idle (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b) (cover : CoveredPrefix e sig b k)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (cmd.index + 1))
    (pending : NetRun.Destroy.Pending cmd (post x.nic.dev cmd))
    (data : NetRun.Destroy.Bytes cmd x.cpu.external) :
    Active e sig b h live j y ∧ ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external := by
  have start := a.scheduled.actual
  have logs := run.logs start cover
  obtain ⟨l,z,o,rfl,path,mt,edge,slot⟩ := run.last
  obtain ⟨kept,_,first⟩ := a.pauses (path.map (Q := Replayed w e sig) fun _ _ _ _ _ q => q.1)
  have current : LivePoll x.nic.cfg x.nic.dev x.cpu.external :=
    .idle (by rw [← start]; exact pre.empty) a.programmed a.rxReady.toProgrammed a.rxReady.cqId
  have irqs := path.map (Q := SlotModel.Interruption w e sig) (fun _ _ _ _ _ q => q.1.1)
  obtain ⟨_,stable,inputs,_⟩ := interruptions hb start cover irqs logs current
  have normal := stable.map (Q := KernelData) (fun _ _ _ _ _ p => p.1.1)
  obtain ⟨before,same⟩ := pre.through hb start cover normal
  have atL := kept.scheduled.actual
  have read : z.nic.dev.ctrl.readRequest = none := by rw [← atL]; exact before.history.read
  have empty : z.nic.dev.ctrl.adminTail = none := by rw [← atL]; exact before.empty
  have viewEq := congrArg (fun d => adminView (post d cmd)) same
  have progress : Progress (post x.nic.dev cmd) (post z.nic.dev cmd) := ⟨read,fun _ _ => viewEq⟩
  have p := progress_pending progress pending (tail := cmd.index + 1) rfl
  have val : (NicBar.Source.reg 0).value (view z) = BitVec.ofNat 32 (cmd.index + 1) := by
    simp only [NicBar.Source.value,View.reg,mt.regs]
    exact tail
  have store := slot.ram
  rw [val] at store
  obtain ⟨after,last⟩ := kept.adminEdge edge cmd store empty p.head
    (p.owed kept.scheduled.dma (data.frame inputs))
  exact ⟨after,fun d mem => (first d mem).trans (last d mem)⟩

theorem Bell.repost (run : Bell w e sig 0x20988f Reg.rxSqDb 1 k x j y)
    (a : Reading e sig b h c live k x)
    (word : (((view x).reg 1).setWidth 32).toNat = (h+33)%65536)
    (desc : RunService.Posted x.cpu.external (h+32) c.id) :
    Active e sig b (h+1) live j y := by
  obtain ⟨l,z,o,rfl,path,mt,_,slot⟩ := run.last
  obtain ⟨⟨prev,before⟩,sq,_⟩ :=
    a.pauses (path.map (Q := Replayed w e sig) fun _ _ _ _ _ q => q.1)
  have data : RunService.Posted z.cpu.external (h+32) c.id :=
    desc.frame fun i hi => sq _ (NicBar.rxByte _ i hi)
  have value : (((view z).reg 1).setWidth 32).toNat = (h+33)%65536 := by
    rw [View.reg,mt.regs]
    exact word
  obtain ⟨tail,after⟩ := before.doorbell slot value data
  exact ⟨prev ++ tail,by rw [← List.append_assoc]; exact after⟩

end Kernel.Proofs.Direct.DmaRun
