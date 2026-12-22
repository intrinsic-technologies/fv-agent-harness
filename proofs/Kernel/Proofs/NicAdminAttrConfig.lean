import Kernel.Proofs.NicAdminAttrTemplate
import Kernel.Proofs.NicAdminAttrDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Attr.Config
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry NicExec EntryRestore.Handoff
open SlotModel.EgressRun.Filter (Template filter_cell)
open IngressFilter (cfgPtr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i j : Nat} {x y : View}

theorem guard (ip : x.pc = 0x209a3d) (sp : x.regs[4] = 0x123fd60)
    (code : Immutable x.ram) : LoaderBoundary.Direction.Guard 48 x
      (fun z => ∃ u, Peer x u ∧ Filled u z) := by
  refine (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Config.copyPeer ip sp code).bind
    (m := 5) fun u pre => ?_
  have rom : Immutable u.ram := by
    apply code.frame
    apply pre.frame.mono
    intro p hp
    unfold imm inText inRO at hp
    unfold outside Window
    omega
  exact (LoaderBoundary.Direction.Checked.NicAdmin.Attr.Config.install pre.pc rom).weaken
    fun _ done => ⟨u,pre,done⟩

structure Prepared (w : InitialWorld) (e : PlatformEnv) (a c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209a74
  ax : c.cpu.GPR[0] = Mac.Copy.index 0
  keep : KeepsRegs [0,1,2,6,7] a.cpu.GPR c.cpu.GPR
  template : Template c.cpu.external
  frame : Frame (kept w) a.cpu.external c.cpu.external
  strings : StringStep a c

theorem prepare (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e a)
    (ip : a.cpu.RIP = 0x209a3d) (sp : a.cpu.GPR[4] = 0x123fd60) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 48 i a (fun _ => Prepared w e a) := by
  have cert := guard (x := view a) ip sp ready.cpu.code
  apply (StringStep.guarded (i := i) (sig := sig) he ready.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,str,live,z,⟨u,pre,done⟩,mt,fr⟩
  rw [done.ram] at fr
  have fixed : Frame (kept w) a.cpu.external c.cpu.external :=
    pre.frameInstalled.trans (fr.mono fun _ hp => hp.1)
  have endReady := ready_quiet ready live
    (path.map (Q := Quiet w e sig) fun _ _ _ _ _ q => q.1.1)
    (fixed.mono fun _ => kept.table ready.cpu.world)
  have reg : c.cpu.GPR = z.regs := mt.regs
  refine ⟨endReady,mt.pc.trans done.pc,by rw [reg,done.ax],?_,?_,fixed,str⟩
  · rw [reg]
    exact pre.keep.trans (done.keep.mono (by simp))
  · exact (template pre ready.cpu.code).frame
      (fr.mono (by
        intro p hp
        apply Inputs.stable ready.cpu.world
        exact Inputs.bss (by unfold Window at hp; unfold inBSS; omega)))

theorem Prepared.source (out : Prepared w e a c) (src : Mac.Copy.Source w a.cpu.external) :
    Mac.Copy.Source w c.cpu.external :=
  fun j => (out.frame _ (kept.source out.ready.cpu.world j)).trans (src j)

def offResult (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window 0x62a9dc 4 p

structure Published (w : InitialWorld) (e : PlatformEnv) (a c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209a8e
  regs : c.cpu.GPR = a.cpu.GPR
  frame : Frame (offResult w) a.cpu.external c.cpu.external
  code : memLoad c.cpu.external 0x62a9dc 32 = 6
  strings : StringStep a c

theorem published (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e a)
    (ip : a.cpu.RIP = 0x209a84) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 1 i a (fun _ => Published w e a) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Attr.Config.publish (x := view a) ip
  apply (StringStep.guarded (i := i) (sig := sig) he ready.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,str,live,z,⟨pc,regs,ram⟩,mt,fr⟩
  rw [ram] at fr
  have fixed : Frame (offResult w) a.cpu.external c.cpu.external :=
    (Frame.afterWrite a.cpu.external 0x62a9dc 6#32 (Frame.refl _) (by decide)
      (P := offResult w) (fun _ hp lo hi => hp.2 ⟨lo,hi⟩)).trans (fr.mono fun _ hp => hp.1)
  have endReady := ready_quiet ready live
    (path.map (Q := Quiet w e sig) fun _ _ _ _ _ q => q.1.1)
    (fixed.mono (by
      intro p hp
      refine ⟨Inputs.stable ready.cpu.world (Inputs.tables hp),?_⟩
      unfold BootPT.area at hp
      unfold Window
      omega))
  refine ⟨endReady,mt.pc.trans pc,mt.regs.trans regs,fixed,?_,str⟩
  have area : Inside (Resume.StableByte w) 0x62a9dc 4 :=
    Validate.bootSafe.mono (fun _ => Inputs.stable ready.cpu.world)
  exact (fr.load (n := 32) area).trans (read_back _ _ 6#32 rfl (by decide))

end Kernel.Proofs.Direct.NicAdmin.Attr.Config
