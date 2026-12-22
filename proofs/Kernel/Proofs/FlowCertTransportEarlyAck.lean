import Kernel.Proofs.FlowCertTransportEarlyLinkRetry

variable [Kernel.Proofs.NetworkConfig]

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

early_guard_full Kernel.Proofs.Direct.NicBar.Ack.Code.headGuard
early_guard_full Kernel.Proofs.Direct.NicBar.Ack.Code.testGuard
early_guard_full Kernel.Proofs.Direct.NicBar.Ack.Code.addGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p exit : Addr} {old head : Fin 32} {dst : BitVec 3} {q : Nat}

theorem ackSelectKept (code : Ack.Code p exit old head dst) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = p)
    (prev : x.cpu.GPR[old].toNat = h) (curr : x.cpu.GPR[head].toNat = q)
    (status : x.cpu.GPR[2] = 1 ∨ x.cpu.GPR[2] = 2)
    (lo : h ≤ q) (bound : q+16 < 0xffffffff) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => GroupSpan w e sig i x j y ∧ y.cpu.GPR = x.cpu.GPR ∧
        ((Skip h q x ∧ y.cpu.RIP = exit) ∨
         (h ≠ q ∧ x.cpu.GPR[2] = 2 ∧ y.cpu.RIP = leaPc p))) := by
  have cmp := Local.Kernel.Proofs.Direct.NicBar.Ack.Code.headGuard (v := view x) code ip prev curr lo bound
  apply (linkRegistersKept (i := i) (sig := sig) he ready cmp).plan.bind
  rintro k a ⟨part,firstPc,regs⟩
  by_cases same : h = q
  · exact .here ⟨part,regs,.inl ⟨.inl same,firstPc.trans (ite_eq_left same)⟩⟩
  have st : a.cpu.GPR[2] = 1 ∨ a.cpu.GPR[2] = 2 := by rw [regs]; exact status
  have test := Local.Kernel.Proofs.Direct.NicBar.Ack.Code.testGuard (v := view a) code (firstPc.trans (ite_eq_right same)) st
  apply (linkRegistersKept (i := k) (sig := sig) he part.ready test).plan.weaken
  rintro j y ⟨tail,secondPc,after⟩
  have now : y.cpu.RIP = if x.cpu.GPR[2] ≠ 2 then exit else leaPc p := by
    change y.cpu.RIP = if a.cpu.GPR[2] ≠ 2 then exit else leaPc p at secondPc
    rw [regs] at secondPc
    exact secondPc
  refine ⟨part.trans tail,after.trans regs,?_⟩
  by_cases ok : x.cpu.GPR[2] = 2
  · exact .inr ⟨same,ok,now.trans (ite_eq_right (fun bad => bad ok))⟩
  exact .inl ⟨.inr ok,now.trans (ite_eq_left ok)⟩

theorem ackPlanKept (code : Ack.Code p exit old head dst) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = p)
    (prev : x.cpu.GPR[old].toNat = h) (curr : x.cpu.GPR[head].toNat = q)
    (status : x.cpu.GPR[2] = 1 ∨ x.cpu.GPR[2] = 2)
    (lo : h ≤ q) (bound : q+16 < 0xffffffff) (bar : x.cpu.GPR[14] = 0xa8000040) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (Ack.Route w e sig p exit dst h q i x) := by
  apply (ackSelectKept code (i := i) (sig := sig) he ready ip prev curr status lo bound).bind
  rintro k a ⟨part,regs,⟨skip,pc⟩|⟨ne,ok,pc⟩⟩
  · exact .here ⟨part.ready,pc,part.string,.inl ⟨skip,regs,part⟩⟩
  have count : a.cpu.GPR[head].toNat = q := by rw [regs]; exact curr
  have cert := Local.Kernel.Proofs.Direct.NicBar.Ack.Code.addGuard (v := view a) code pc count bound
  apply (linkRegistersKept (i := k) (sig := sig) he part.ready cert).plan.bind
  rintro l z ⟨added,atStore,after⟩
  have data : z.cpu.GPR = updated x.cpu.GPR dst q := by
    change z.cpu.GPR = updated a.cpu.GPR dst q at after
    rw [regs] at after
    exact after
  have send := code.bar.plan (i := l) (sig := sig) he added.ready atStore (Ack.base code data bar)
  have write := barPlan send added.ready.cpu.world added.ready.cpu.free
    (fun eq => code.bar.notExec (atStore.symm.trans eq))
    (fun eq => Bar.firstNotRx code.bar (atStore.symm.trans eq))
  apply (write.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ step => step.relabel (.inr (.inr (.inr step.logged.1))))).plan.weaken
  rintro j y ⟨str,post⟩
  exact ⟨post.ready,post.pc,(part.string.trans added.string).trans str,
    .inr ⟨ne,ok,post.regs.trans data,l,z,part.trans added,atStore,
      post.credit bound (Ack.value data bound)⟩⟩

end Kernel.Proofs.Direct.NetRun.Early
