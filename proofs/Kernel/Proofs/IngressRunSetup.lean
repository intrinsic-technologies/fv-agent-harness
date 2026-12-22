import Kernel.Proofs.IngressRunNic
import Kernel.Proofs.RunColdRetention
import Kernel.Proofs.NicExecPrologue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k : Nat} {o : StepObs} {J : Strengthening} {t : BusCpu}

theorem replayRoot (he : EnvValid c6iMetalLayout e) (chk : BootPair.ReplayCheck w e a)
    (bus : BusStep e a t) : t.CR3 = a.cpu.CR3 := by
  cases chk with
  | issue proof =>
    obtain ⟨bd,clear,_,site,g⟩ := proof
    obtain ⟨u,_,step,raw⟩ := Verified.issue site.checked bd clear site.bytes g
    rw [RunSecurity.bus_unique bus step]
    exact congrArg (·.CR3) raw.fixed
  | enter bd ctx pending =>
    rw [RunSecurity.bus_unique bus (Nmi.uniform_enter bd ctx pending).1]
    rfl
  | leave paused =>
    rw [RunSecurity.bus_unique bus (Nmi.uniform_leave paused he).1]
    rfl

theorem coldRoot (hb : Booted pin w e b) (path : Span e sig (Nmi.Tracked w e sig) 0 b i a) :
    a.cpu.CR3 = 0x1a00000 := by
  refine path.fold (fun _ x => x.cpu.CR3 = 0x1a00000)
    ((entry hb).root.trans (congrArg LayoutConfig.kernelPml4 hb.1.1.layoutIsC6iMetal)) ?_
  intro j x y o prev edge checked
  obtain ⟨t,bus,rfl,_⟩ := retired_iff.mp edge
  exact (replayRoot hb.2.1 checked.replay bus).trans
    ((raised_fields (sig j) x).2.2.2.2.2.2.2.1.trans prev)

structure RamfsReturn (e : PlatformEnv) (sig : SignalSchedule) (b a : PlatformState)
    (k : Nat) : Prop where
  paging : Paging.Returned e sig b k (traceWith e sig b k)
  pc : a.cpu.RIP = 0x20802d
  sp : a.cpu.GPR[4] = 0x123ffe0
  bp : a.cpu.GPR[5] = 0x123fff0
  tables : Frame BootPT.area (traceWith e sig b k).cpu.external a.cpu.external
  nic : Frame (Window 0x62a9c0 48) (traceWith e sig b k).cpu.external a.cpu.external

theorem RamfsReturn.start (h : RamfsReturn e sig b a k) (hb : Booted pin w e b)
    (atA : ColdPhase.At w e sig b i a) : NicExec.Start w e a := by
  have dma := RunCold.dma hb atA
  have tables := h.paging.tables.frame h.tables
  refine NicExec.Start.ofBoot hb dma.ready atA.reached.hb.cold (coldRoot hb atA.path)
    tables.boot tables.devices (dma.backing hb) h.pc h.sp h.bp (Frame.trans ?_ h.nic)
  apply h.paging.data.mono
  intro p hp
  exact ⟨.inr (by unfold inBSS; unfold Window at hp; omega),
    by unfold Window at *; omega⟩

end Kernel.Proofs.Direct.RunIngress
