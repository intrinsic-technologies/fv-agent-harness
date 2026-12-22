import Kernel.Proofs.FlowCertTransportEarlyAck

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open NicBar.Ack
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.Ack.statusGuard
early_guard_full Kernel.Proofs.Direct.NicBar.Ack.firstWord
early_guard_full Kernel.Proofs.Direct.NicBar.Ack.secondWord

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

structure AckCheck (pc test down next : Addr) : Prop where
  status : ∀ {v : View}, v.pc = pc → v.regs[2] = 1 ∨ v.regs[2] = 2 →
    DirGuard 2 v (Output (if v.regs[2] ≠ 2 then 0x208ed0 else test) v.regs v.ram)
  check : ∀ {v : View}, v.pc = test → v.regs[5] = 0x123ffd0 →
    DirGuard 2 v (Output (if memLoad v.ram 0x123ffa4 32 = 0 then down else next) v.regs v.ram)

theorem firstAckCheck : AckCheck 0x20927e 0x209287 0x20928d 0x2092b0 :=
  ⟨fun ip st => Local.Kernel.Proofs.Direct.NicBar.Ack.statusGuard ip20927e ip209281 (by decide +kernel) rfl ip st,
    Local.Kernel.Proofs.Direct.NicBar.Ack.firstWord⟩

theorem secondAckCheck : AckCheck 0x2093d5 0x2093de 0x208ed0 0x2093e8 :=
  ⟨fun ip st => Local.Kernel.Proofs.Direct.NicBar.Ack.statusGuard ip2093d5 ip2093d8 (by decide +kernel) rfl ip st,
    Local.Kernel.Proofs.Direct.NicBar.Ack.secondWord⟩

variable {pc test down next : Addr}

variable [Kernel.Proofs.NetworkConfig]

theorem ackDecisionKept (code : AckCheck pc test down next) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = pc) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (status : x.cpu.GPR[2] = 1 ∨ x.cpu.GPR[2] = 2) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Ack.Branch w e sig down next i x) := by
  have cert := code.status (v := view x) ip status
  apply (linkRegistersKept (i := i) (sig := sig) he ready cert).plan.bind
  rintro k a ⟨part,atTest,regs⟩
  by_cases ok : x.cpu.GPR[2] = 2
  · have bp' : a.cpu.GPR[5] = 0x123ffd0 := by rw [regs]; exact bp
    have check := code.check (v := view a) (atTest.trans (ite_eq_right (fun ne => ne ok))) bp'
    apply (linkRegistersKept (i := k) (sig := sig) he part.ready check).plan.weaken
    rintro j y ⟨last,rip,final⟩
    refine ⟨part.trans last,final.trans regs,.inr ⟨ok,?_⟩⟩
    rw [Drain.word_frame (x := a) (y := y) ready.cpu.world last.frame]
    exact rip
  exact .here ⟨part,regs,.inl (atTest.trans (ite_eq_left ok))⟩

end Kernel.Proofs.Direct.NetRun.Early
