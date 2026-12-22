import Kernel.Proofs.NicBarControlRun
import Kernel.Proofs.FlowCertGuardBridge

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open FlowCert
set_option autoImplicit false
set_option maxHeartbeats 350000

def ControlSite (x : View) (pc : Addr) (op : Form) : Prop :=
  (Site pc op ∧ ∀ s, SafeLog (op.eval x s).write.journal) ∨
  (DmaSite pc op ∧ ∀ s m, Frame ControlMem m ((op.eval x s).write.ram m))

inductive ControlPath : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → ControlPath 0 x Q
  | issue {n x Q pc op} : ControlSite x pc op → x.pc = pc → op.guard x →
      (∀ sample, ControlPath n ((op.eval x sample).apply x) Q) → ControlPath (n+1) x Q

variable {x : View} {n m : Nat} {Q R : View → Prop} {pc : Addr} {op : Form}
  {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem ControlSite.guard (site : ControlSite x pc op) : SafeSite x pc op :=
  site.imp id And.left

theorem ControlPath.checked (path : ControlPath n x Q) : GuardPath n x Q := by
  induction path with
  | done result => exact .done result
  | issue site ip g _ ih => exact .issue site.guard ip g ih

theorem ControlPath.ofGuard (path : NicExec.GuardCert n x Q) : ControlPath n x Q := by
  induction path with
  | done result => exact .done result
  | issue site ip g safe _ ih => exact .issue (.inl ⟨site,safe⟩) ip g ih

theorem ControlPath.bind (path : ControlPath n x Q) (next : ∀ y, Q y → ControlPath m y R) :
    ControlPath (n+m) x R := by
  induction path with
  | done result => rw [Nat.zero_add]; exact next _ result
  | issue site ip g _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip g fun sample => ih sample next

theorem ControlPath.iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {j y}, j < limit → I j y → ControlPath cost y (I (j+1)))
    {j} (left : Nat) (count : j+left = limit) (h : I j x) :
    ControlPath (cost * left) x (I limit) := by
  induction left generalizing j x with
  | zero =>
    have eq : j = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

theorem ControlPath.atPc (eq : x.pc = pc)
    (path : ControlPath n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : ControlPath n x Q := by
  rw [← eq] at path
  exact path

variable [Kernel.Proofs.NetworkConfig]

theorem ControlSite.retired (site : ControlSite x pc op) (ip : x.pc = pc)
    (g : op.guard x) (ready : Live.Ready w e b) (back : DmaBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (mt : Matches x (view b)) :
    ∃ r, retiredMemory e b = some r ∧ Frame ControlMem b.cpu.external r := by
  have atSite : b.cpu.RIP = pc := mt.pc.trans ip
  rcases site with ⟨ordinary,_⟩|⟨dma,keep⟩
  · obtain ⟨t,issue⟩ := ready.issue clear (atSite.symm ▸ ordinary) (ordinary.stable mt g).1
    refine ⟨_,issue.uniform.1.ram,issue.frame.mono ?_⟩
    intro p hp
    apply Workspace.device ready.cpu.world
    have hit := hp.writable ready.dma
    unfold Config.writable Config.bar0Range at hit
    rw [ready.dma,ready.bar] at hit
    exact hit
  · obtain ⟨g',same⟩ := dma.stable mt g
    obtain ⟨t,issue⟩ := ordinaryStep (op := op) ready back clear (.inr (atSite.symm ▸ dma)) g'
    refine ⟨_,issue.step.ram,?_⟩
    rw [issue.raw.bus,Write.projection,same]
    exact keep _ _

end Kernel.Proofs.Direct.NicBar
