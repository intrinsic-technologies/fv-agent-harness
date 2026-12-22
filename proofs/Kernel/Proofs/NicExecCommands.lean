import Kernel.Proofs.NicExecCommandRss

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k l h t start : Nat} {regs r : Regs}
  {sp ptr dst ret p : Addr} {m n : Ram}

theorem Entered.rxSq (p : Entered w e sig b t regs start 8 0x209134 i x)
    (hb : Booted pin w e b) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (Outcome w e sig b t regs start) := by
  refine (p.run hb (by decide) (by decide) (.inr (.inr (.inr rfl)))).bind ?_
  rintro j y (down | q)
  · exact .here (.inl down)
  obtain ⟨⟨prior,back,bp,base⟩,copy⟩ := p.cmd.returned q.back
  have next := Queue.rssCommand (m := y.cpu.external) hb q.cursor.caller back q.ax q.reply (copy q.ax)
  exact next.plan.bind fun entry => q.cursor.finish hb entry bp base

theorem Start.commands (s : Start w e sig b t regs r i x) (hb : Booted pin w e b)
    (pre : RunGuardCold.AdminPrefix w e sig b i x) (tables : UserRun.TableFrame b x) :
    Resume.Plan e sig (Assembly.Tick w e sig b) i x (Outcome w e sig b t regs i) := by
  refine (s.queues hb pre tables).bind ?_
  rintro j y (down | txCq)
  · exact .here (.inl down)
  refine (txCq.txCq hb).bind ?_
  rintro k z (down | txSq)
  · exact .here (.inl down)
  refine (txSq.txSq hb).bind ?_
  rintro l d (down | rxCq)
  · exact .here (.inl down)
  refine (rxCq.rxCq hb).bind ?_
  rintro a v (down | rxSq)
  · exact .here (.inl down)
  exact rxSq.rxSq hb

end Kernel.Proofs.Direct.NicExec.Admin
