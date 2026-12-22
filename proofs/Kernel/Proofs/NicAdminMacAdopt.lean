import Kernel.Proofs.NicAdminMacLoop
import Kernel.Proofs.EgressRunHistory
import Kernel.Proofs.NicExecMacLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac.Copy
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicExec EgressRun EntryRestore.Handoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {a b c b₀ : PlatformState}

structure Copied (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209a84
  state : traceWith e sig b₀ j = c
  cov : CoveredPrefix e sig b₀ j
  mac : Adopted w e sig b₀ j
  checks : ∀ k < j, MacLog.Checks w e sig b₀ k
  equal : MacCompare.Equal c.cpu.external
  dev : c.nic.dev = b.nic.dev
  keep : KeepsRegs [0,1] b.cpu.GPR c.cpu.GPR
  frame : Frame (Kept w) b.cpu.external c.cpu.external
  strings : StringStep b c

theorem Position.equal (h : Position w e sig b₀ b 6 j c) :
    MacCompare.Equal c.cpu.external := by
  intro t ht
  let u : Fin 6 := ⟨t,ht⟩
  have addr := (h.phase.cursor.history.seen (h.phase.cursor.complete u)).1
  rw [h.state] at addr
  exact (h.src u).trans addr.symm

theorem adoptLogged (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (fresh : RunMac.Fresh w e sig b₀ i) (hist : NicAdmin.History w e sig b₀ i b)
    (idle : FlowCert.AdminIdle b.nic.dev) (head : b.nic.dev.adminHead = 2)
    (ok : b.nic.dev.ctrl.failed = false) (validMac : w.deviceMac.isValidUnicast = true)
    (src : Source w b.cpu.external) (ip : b.cpu.RIP = 0x209a74)
    (bx : b.cpu.GPR[3] = 0x123fe98) (ax : b.cpu.GPR[0] = index 0) :
    Resume.PlanCost e sig (Logged w e sig b₀) 24 i b (Copied w e sig b₀ b) := by
  have phase : CopyPhase w e sig b₀ i 0 := by
    apply CopyPhase.ofFresh fresh _ _ _ validMac
    all_goals rw [hist.state]
    · exact hist
    · exact head
    · exact ok
  have entry : Loop w e sig b₀ b 0 i b :=
    ⟨⟨h.toReady,hist.state,phase,fresh.checked,idle,rfl,src,.refl _ _,.refl _,⟨rfl,rfl⟩⟩,ip,ax⟩
  apply (entry.runLogged he bx 6 rfl).history.weaken
  rintro j c ⟨path,_,out,pc,_⟩
  have live := ready_quiet h out.ready (path.map (fun _ _ _ _ _ q => q.1.1))
    (out.frame.mono fun _ hp => Kept.table h.cpu.world hp)
  exact ⟨live,pc,out.state,out.phase.admin.covers,out.phase.finish.1,out.checks,out.equal,
    out.dev,out.keep,out.frame,out.strings⟩

end Kernel.Proofs.Direct.NicAdmin.Mac.Copy
