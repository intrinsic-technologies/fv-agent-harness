import Kernel.Proofs.FlowCertTransportEarlyOwner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Output)
open NicBar.Header
open EntryRestore.Handoff (quietES)
open EntryRestore.Nic.Link (counter)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

early_guard_full Kernel.Proofs.Direct.NicBar.Header.Sites.compareGuard
early_guard_full Kernel.Proofs.Direct.NicBar.Header.Sites.branchGuard

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {p : Addr} {op : UInt8} {up : Bool}

theorem decideOwnerKept (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (ip : x.cpu.RIP = checkPc p) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 7 i x
      (Decision w e sig p op i x) := by
  have cert := Local.Kernel.Proofs.Direct.NicBar.Header.Sites.compareGuard (x := view x) code ip
  apply (groupRegistersKept (sig := sig) (i := i) he ready cert.direction
    (fun _ out => out.1.2.2)).history.bind (m := 1)
  rintro k a ⟨_,lo,part,v,⟨⟨atJump,regs,_⟩,cond⟩,mt⟩
  have addr := mt.pc.trans atJump
  have values : a.cpu.GPR = compared op x.cpu.GPR := mt.regs.trans regs
  have taken : condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) = true ↔ busy op x.cpu.GPR := by
    rw [mt.flags]
    exact cond
  have branch := Local.Kernel.Proofs.Direct.NicBar.Header.Sites.branchGuard (v := view a) code addr
  have dest : (if condHolds 5 (StatusFlags.ofRFLAGS (view a).flags) then busyPc p else markPc p) =
      destination p op x.cpu.GPR := by
    unfold destination
    by_cases yes : busy op x.cpu.GPR
    · rw [ite_eq_left (taken.mpr yes),ite_eq_left yes]
    · rw [ite_eq_right (fun p => yes (taken.mp p)),ite_eq_right yes]
  rw [dest] at branch
  apply (captureBranchKept (sig := sig) (i := k) he part.ready branch).weaken
  intro j y out
  obtain ⟨t,s,o,le,rfl,path,same,priv,edge⟩ := out.last
  refine ⟨part.trans out.toGroupSpan,out.next,out.regs.trans values,
    t,s,o,Nat.le_trans lo le,rfl,part.path.trans path,priv,same.pc.trans addr,
    same.regs.trans values,?_,edge⟩
  change condHolds 5 (StatusFlags.ofRFLAGS (view s).flags) = true ↔ _
  rw [same.flags]
  exact taken

theorem headerProbeKept (code : Sites p op) (he : EnvValid c6iMetalLayout e)
    (ready : NicBar.Ready w e x) (pre : Start p op h up x) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 12 i x
      (Probe w e sig p op h up i x) := by
  apply (readOwnerKept code (i := i) (sig := sig) he ready pre).bind (m := 7)
  intro k a read
  exact (decideOwnerKept code (i := k) (sig := sig) he read.ready read.pc).weaken
    (fun out => code.probeResult pre read out)

end Kernel.Proofs.Direct.NetRun.Early
