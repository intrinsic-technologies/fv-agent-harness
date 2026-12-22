import Harness.Proofs.ProcessCoreWalk

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open X86.Machine X86Proofs Kernel.Spec.Guarantees Kernel.Spec.Execution
open Harness.Spec.Runtime JobChannel.Startup JobChannel.Controller JobChannel.Gate
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.Harness.Proofs.ProcessSlotTransport
open Kernel.Proofs.Direct (pin_eq_pinned)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

private def exitStub : Region := ⟨0x13,[0x48,0x63,0xf8,0xb8,0x19,0,0,0,0x0f,0x05]⟩

private theorem exit_bytes (ed : Edition) : exitStub.found (Built.image ed) := by
  cases ed with
  | compact t => exact Built.regionOfTemplate (.compact t) .primeCounting (exitStub) rfl
  | extended t => exact Built.regionOfTemplate (.extended t) .tokenDenial (exitStub) rfl

variable {ed : Edition} {s : CPU} {r : KernelRun} {k n : Nat}

private theorem exit_path (h : Controller.Placed (Built.image ed) s 0x13) :
    ∃ t, Compiled.Route exitStub s t ∧ gpr t 0 = 25 ∧ CodeAt t [15,5] := by
  have p := Compiled.start (h.site (exit_bytes ed))
  obtain ⟨a,pa,_⟩ := Compiled.exec p 0x16
    (movsxd_r64_r32_effect_step 0x100000013 0x48 (by decide) 0xf8 (by decide))
    (movsxd_r64_r32_effect_exact 0x100000013 0x48 (by decide) 0xf8 (by decide))
    p.rip rfl rfl rfl rfl
  obtain ⟨t,pt,e⟩ := Compiled.exec pa 0x1b
    (mov_r32_imm32_effect_step 0x100000016 0xb8 (by decide) 25)
    (mov_r32_imm32_effect_exact 0x100000016 0xb8 (by decide) 25)
    pa.rip rfl rfl rfl rfl
  refine ⟨t,pt.encoded,e.writes,?_⟩
  have code := pt.toSite.part [15,5] rfl rfl
  rw [← pt.rip] at code
  exact fun u hu => (code _ (mem_codeRange _ _ u hu)).2

theorem terminal
    {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}
    (trace : Scheduled r k n) (transport : SlotTransportFor forms)
    (supported : Supported r forms) : Terminal r k n ed := by
  intro i s p h
  obtain ⟨t,path,ax,code⟩ := exit_path h
  rcases p.follow trace transport supported path with done | ⟨l,quiet,z⟩
  · exact ⟨done.unobserved trace (.inr p.user) (Nat.le_refl n),
      fun _ => p.before.silent done⟩
  rcases z.ready trace with done | ⟨j,idle,w,lt,go⟩
  · exact ⟨(quiet.trans done).unobserved trace (.inr p.user) (Nat.le_refl n),
      fun _ => z.before.silent done⟩
  have pair := aligned_iff.mp w.matched
  obtain ⟨call,_⟩ := guestSyscall (boot_fixed r)
    (trace.covered.mono (show k+j+1 ≤ k+n by omega)) w.user go w.clear.singleStep pair.2 pair.1 code
  rw [pin_eq_pinned] at call
  have reg : (r.state (k+j)).cpu.GPR[0] = gpr t 0 := w.matched.regs.arg 0 (by decide)
  have exit : ProcessView.nr r.state (k+j) = 25 := by rw [ProcessView.nr,reg,ax]; rfl
  refine ⟨blank_join ((quiet.trans idle).unobserved trace (.inr p.user) w.hi)
    (quiet_after_exit trace.kernel trace.first trace.covered trace.view lt call exit),?_⟩
  intro user
  have ended := trace.view.exit 2 (k+j) (by omega) (by omega) call exit
  exact (ended (k+n) (by omega) (Nat.le_refl _) user
    ((controller_pid trace.kernel trace.covered user).trans
      (controller_pid trace.kernel (trace.covered.mono (by omega)) w.user).symm)).elim

end JobChannel.HTTPS.Agent.ProcessCore
