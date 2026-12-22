import Kernel.Proofs.BootContinuationSlotRoot
import Kernel.Proofs.BootContinuationSlotDma
import Kernel.Proofs.HighCertSlotDma
import Kernel.Proofs.BootContinuationDma
import Kernel.Proofs.BootContinuationPrefix
import Kernel.Proofs.HighCertWitness

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {b c : PlatformState} {o : StepObs} {op : Form} {pc : Addr}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {Q : View → Prop}

namespace HighCert

theorem Origin.modelReplay (site : Origin D J x pc op) (ready : Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) (hm : restricted w b.cpu.external)
    (ip : x.pc = pc) (same : Matches D x (view b)) (guard : op.guard x) :
    BootPair.ModelReplay w e sig i b := by
  intro state source start model K a ctx
  have g := (site.stable same guard).1
  have rip : b.cpu.RIP = pc := same.pc.trans ip
  cases site with
  | direct s => exact BootPair.ModelReplay.site ready.cpu clear s rip g ctx
  | memory s _ =>
    exact BootPair.ModelReplay.high ready.cpu clear hm ready.root ready.tables s s.present rip g ctx
  | dma s _ => exact BootPair.ModelReplay.dmaStore ready.cpu clear ready.backed s rip g ctx

theorem Trace.modelReplay (h : Trace D J w e sig i b c o) (hm : restricted w b.cpu.external) :
    BootPair.ModelReplay w e sig i b := by
  cases h with
  | issue t => exact t.site.modelReplay t.ready t.clear hm t.ip t.same t.guard
  | enter _ trip => exact (BootPair.ModelReplay.liveInterrupt trip).1
  | leave _ trip => exact (BootPair.ModelReplay.liveInterrupt trip).2

theorem Trace.retain (h : Trace D J w e sig i b c o) (hm : restricted w b.cpu.external) :
    restricted w c.cpu.external := by
  cases h with
  | issue t =>
    obtain ⟨u,issued,svc⟩ := t.bus
    have hw := t.ready.cpu.world
    have raised : restricted w (raiseSignal (sig i) b).cpu.external := by
      rw [(raised_fields (sig i) b).2.2.2.2.1]
      exact hm
    have cpu : restricted w u.external.ram := by
      rw [issued.ram]
      apply raised.frame
      intro p hp
      exact BootPair.highKeep hw raised issued.allowed p (fun hr => hp hr.1)
    exact cpu.frame (svc.frame.mono fun p hp hit =>
      (outside_bounds hw hp).2.2.2.1
        (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit))
  | enter ready trip =>
    have q : NicExec.Quiet w e sig i b c o := .enter ready.toReady trip
    exact hm.frame (q.tracked.frame.mono fun _ hp => .inr (.inr hp))
  | leave _ trip =>
    have q := (NicExec.Quiet.leave trip).tracked
    exact hm.frame (q.frame.mono fun _ hp => .inr (.inr hp))

end HighCert

theorem SlotModel.HighCert.Origin.modelReplay
    (site : SlotModel.HighCert.Origin D J x pc op) (ready : SlotModel.Ready w e b)
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) (hm : restricted w b.cpu.external)
    (root : SlotModel.HighRoot b.cpu.external b.cpu.CR3) (back : FlowCert.DmaBacked b.cpu.external)
    (ip : x.pc = pc) (same : HighCert.Matches D x (view b)) (guard : op.guard x) :
    BootPair.ModelReplay w e sig i b := by
  intro state source start model K a ctx
  have g := (site.stable same guard).1
  have rip : b.cpu.RIP = pc := same.pc.trans ip
  cases site with
  | direct s => exact BootPair.ModelReplay.slot ready clear s rip g ctx
  | memory s _ =>
    exact BootPair.ModelReplay.slotHighRoot ready clear hm root s s.present rip g ctx
  | dma s _ => exact BootPair.ModelReplay.slotDma ready clear back s rip g ctx

namespace BootPair

def Paired (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (P : Check) : Check :=
  fun k a d obs => P k a d obs ∧ ModelReplay w e sig k a

variable {P : Check} {R : Resume.Post}

end BootPair

end Kernel.Proofs.Direct
