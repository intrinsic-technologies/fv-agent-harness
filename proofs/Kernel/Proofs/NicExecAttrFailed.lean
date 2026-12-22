import Kernel.Proofs.NicExecAttrRequest
import Kernel.Proofs.NicExecDirectionAttribute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.AttrReturn
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 270000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c d : PlatformState} {i j k : Nat} {r : Regs}

structure Down (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (i : Nat) (b : PlatformState) (k : Nat) (d : PlatformState) : Prop where
  ready : NicBar.Ready w e d
  pc : d.cpu.RIP = 0x208ed0
  sp : d.cpu.GPR[4] = 0x123fe90
  bp : d.cpu.GPR[5] = r[5]
  path : Span e sig (PC.protect (Guarded w e sig)) i b k d
  fields : StringStep b d
  frame : Frame (Resume.StableByte w) b.cpu.external d.cpu.external
  cut : ∃ j c, AtResult w e sig r 0 i b j c ∧
    Span e sig (PC.protect (Guarded w e sig)) j c k d ∧ Queue.Advance w e 0x208ed0 c d

theorem AtResult.down (out : AtResult w e sig r 0 i b j c) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 j c (Down w e sig r i b) := by
  have zero : (view c).regs[0].setWidth 32 = 0 := by
    change c.cpu.GPR[0].setWidth 32 = 0
    rw [out.result]
    rfl
  have cert := LoaderBoundary.Direction.Checked.NicExec.Queue.attributeResult (x := view c) out.pc
  rw [Queue.resultPC,ite_eq_left zero] at cert
  apply (Queue.branchString (i := j) (sig := sig) he out.ready cert).history.weaken
  rintro k d ⟨path,_,fields,next⟩
  exact ⟨next.ready,next.pc,(next.regs 4 (by decide) (by decide)).trans out.sp,
    (next.regs 5 (by decide) (by decide)).trans out.bp,out.path.trans path,
    out.strings.trans fields,out.frame.trans next.frame,j,c,out,path,next⟩

theorem HostReturn.rejected (host : HostReturn w e r b) (he : EnvValid c6iMetalLayout e)
    (bad : b.cpu.GPR[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 13 i b (Down w e sig r i b) :=
  (host.failure he bad).bind (m := 2) fun {_ _} out => out.down he

theorem Down.silent (out : Down w e sig r i b k d)
    (recov : NicAdmin.Mac.Recovering b) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (cur : RunMac.Cursor w e sig model i b) :
    NicAdmin.Mac.Recovering d ∧ RunMac.Cursor w e sig model k d ∧
    Span e sig NicAdmin.Silent i b k d := by
  obtain ⟨after,silent⟩ := recov.through dma (out.path.map (Q := Quiet w e sig)
    fun _ _ _ _ _ q => q.1.1)
  exact ⟨after,cur.through out.ready.cpu.world (out.path.map fun _ _ _ _ _ q =>
    .quiet q.1) silent,silent⟩

end Kernel.Proofs.Direct.NicExec.AttrReturn
