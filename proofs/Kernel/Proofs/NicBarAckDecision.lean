import Kernel.Proofs.NicBarAckCompare
import Kernel.Proofs.NicBarAckHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Ack
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open LoaderBoundary.Direction (Guard)
open EntryRestore.Nic.Link (Output)
open Drain (word)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Decision (pc test down next : Addr) : Prop where
  status : ∀ {v : View}, v.pc = pc → v.regs[2] = 1 ∨ v.regs[2] = 2 →
    Guard 2 v (Output (if v.regs[2] ≠ 2 then 0x208ed0 else test) v.regs v.ram)
  check : ∀ {v : View}, v.pc = test → v.regs[5] = 0x123ffd0 →
    Guard 2 v (Output (if memLoad v.ram 0x123ffa4 32 = 0 then down else next) v.regs v.ram)

omit [Kernel.Proofs.NetworkConfig] in
theorem firstDecision : Decision 0x20927e 0x209287 0x20928d 0x2092b0 :=
  ⟨fun ip st => statusGuard ip20927e ip209281 (by decide +kernel) rfl ip st,firstWord⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem secondDecision : Decision 0x2093d5 0x2093de 0x208ed0 0x2093e8 :=
  ⟨fun ip st => statusGuard ip2093d5 ip2093d8 (by decide +kernel) rfl ip st,secondWord⟩

structure Branch (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (down next : Addr) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState)
    : Prop extends GroupSpan w e sig i x j y where
  regs : y.cpu.GPR = x.cpu.GPR
  pathOut : y.cpu.RIP = 0x208ed0 ∨
    (x.cpu.GPR[2] = 2 ∧ y.cpu.RIP = if word y = 0 then down else next)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {pc test down next : Addr} {i : Nat} {x : PlatformState}

theorem Decision.plan (code : Decision pc test down next) (he : EnvValid c6iMetalLayout e)
    (ready : Ready w e x) (ip : x.cpu.RIP = pc) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (status : x.cpu.GPR[2] = 1 ∨ x.cpu.GPR[2] = 2) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Branch w e sig down next i x) := by
  have cert := code.status (v := view x) ip status
  apply (registers (i := i) (sig := sig) he ready cert).plan.bind
  rintro k a ⟨part,atTest,regs⟩
  by_cases ok : x.cpu.GPR[2] = 2
  · have bp' : a.cpu.GPR[5] = 0x123ffd0 := by rw [regs]; exact bp
    have check := code.check (v := view a) (atTest.trans (ite_eq_right (fun ne => ne ok))) bp'
    apply (registers (i := k) (sig := sig) he part.ready check).plan.weaken
    rintro j y ⟨last,rip,final⟩
    refine ⟨part.trans last,final.trans regs,.inr ⟨ok,?_⟩⟩
    rw [Drain.word_frame (x := a) (y := y) ready.cpu.world last.frame]
    exact rip
  exact .here ⟨part,regs,.inl (atTest.trans (ite_eq_left ok))⟩

end Kernel.Proofs.Direct.NicBar.Ack
