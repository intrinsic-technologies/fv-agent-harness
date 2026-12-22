import Kernel.Proofs.RunServiceTick
import Kernel.Proofs.RunServicePosted

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {v : BitVec 32}
  {h pos id k : Nat} {c : RxCompletion} {live : List RxCompletion}
  {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {t : BusCpu}

theorem Running.repostProgrammed (a : Running e sig b k h (c :: live) x)
    (_bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb v)
    (_word : v.toNat = (h+33)%65536) (_desc : Posted x.cpu.external (h+32) c.id) :
    let u := handled x.nic.cfg x.nic.dev t.external.ram
    Programmed x.nic.cfg u.nic u.ram := by
  rw [store]
  exact a.programmed.rxDoor a.armed.events v

theorem Running.repostOwned (a : Running e sig b k h (c :: live) x)
    (_bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb v)
    (word : v.toNat = (h+33)%65536) (desc : Posted x.cpu.external (h+32) c.id) :
    Owned (Origin e sig b k) (h+1) live (produced e sig b k)
      (handled x.nic.cfg x.nic.dev t.external.ram) := by
  rw [store]
  have pre : Owned (Origin e sig b k) h (c :: live) (produced e sig b k)
      (beginStep x.nic.cfg x.nic.dev x.cpu.external) :=
    ⟨a.ring,a.enabled,a.toScheduled.count⟩
  exact pre.capture a.dma a.armed.events word desc

theorem Running.repostTargets (a : Running e sig b k h (c :: live) x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb v)
    (word : v.toNat = (h+33)%65536) (desc : Posted x.cpu.external (h+32) c.id) :
    DmaRun.ServiceTargets x.nic.cfg x.nic.dev t.external.ram (e.nicInput x.stepNum) :=
  (a.repostOwned bus store word desc).targets a.dma _
    (a.repostProgrammed bus store word desc)

theorem Running.repost (a : Running e sig b k h (c :: live) x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb v)
    (word : v.toNat = (h+33)%65536) (desc : Posted x.cpu.external (h+32) c.id) :
    ∃ tail, Running e sig b (k+1) (h+1) (live ++ tail)
      (complete e (raiseSignal (sig k) x) t).1 := by
  exact a.toScheduled.tick bus (a.repostOwned bus store word desc)
    (a.repostProgrammed bus store word desc)

end Kernel.Proofs.Direct.RunService
