import Kernel.Proofs.NicExecAttrResume

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.AttrReturn
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j : Nat} {r : Regs} {p : Addr}

def Kept (w : InitialWorld) (p : Addr) : Prop :=
  Resume.StableByte w p ∧ ¬ Window 0x123fd58 8 p

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.outer (hw : valid w) (hp : Outer p) : Kept w p := by
  refine ⟨Inputs.stable hw (.inl ?_),?_⟩
  · unfold Workspace
    unfold Outer Window at hp
    omega
  · unfold Outer Window at hp
    unfold Window
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.tables (hw : valid w) (hp : BootPT.area p) : Kept w p := by
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

structure AtRequest (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : Regs) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  call : NicAdmin.Submit.Call w e 0x123fd58 0x123ff18 0x2099ce 1 FlowCert.attributeBytesArray c
  si : c.cpu.GPR[6] = 0x123fe98
  dx : c.cpu.GPR[2] = 0xb2d05e00
  cx : c.cpu.GPR[1] = 0x17d78400
  bp : c.cpu.GPR[5] = 0x123fe80
  bx : c.cpu.GPR[3] = 0x123fe98
  base : c.cpu.GPR[12] = 0xb2d05e00
  zero : c.cpu.GPR[14] = 0
  saved : NicAdmin.Attr.Saved r c.cpu.external
  path : Span e sig (PC.protect (Guarded w e sig)) i b j c
  strings : StringStep b c
  frame : Frame (Kept w) b.cpu.external c.cpu.external

theorem requestCall (host : HostReturn w e r b) (tail : memLoad b.cpu.external 0x62a9e0 16 = 1)
    (ready : NicBar.Ready w e c) (pc : c.cpu.RIP = 0x209d70) (sp : c.cpu.GPR[4] = 0x123fd58)
    (di : c.cpu.GPR[7] = 0x123ff18) (fr : Frame (Kept w) b.cpu.external c.cpu.external)
    (ret : Frame (Resume.StableByte w) (memStore b.cpu.external 0x123fd58 0x2099ce#64)
      c.cpu.external) :
    NicAdmin.Submit.Call w e 0x123fd58 0x123ff18 0x2099ce 1 FlowCert.attributeBytesArray c := by
  have count : Inside (Kept w) 0x62a9e0 2 := by
    refine ⟨by decide,by decide,?_⟩
    intro a lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨Inputs.stable ready.cpu.world (.inl ?_),?_⟩
    · unfold Workspace; omega
    · unfold Window; omega
  have stack : Inside (Resume.StableByte w) 0x123fd58 8 := by
    refine ⟨by decide,by decide,?_⟩
    intro a lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact Inputs.stable ready.cpu.world (.inl (by unfold Workspace; omega))
  refine ⟨ready,.inl rfl,pc,sp,di,by decide,by decide,
    (fr.load (n := 16) count).trans tail,by decide,
    (ret.load (n := 64) stack).trans (word64_at _ _ _),?_⟩
  have bytes := host.bytes.frame fr (by decide) (fun _ hp => Kept.outer ready.cpu.world (.inr hp))
  intro n hn
  change peek c.cpu.external (BitVec.ofNat 64 0x123ff18 + BitVec.ofNat 64 n) = _
  rw [FlowCert.attributeBytesArray,FlowCert.tabulateGet _ hn,← BitVec.ofNat_add]
  exact bytes n hn

theorem HostReturn.success (host : HostReturn w e r b) (he : EnvValid c6iMetalLayout e)
    (ok : b.cpu.GPR[0].setWidth 32 ≠ 0) (tail : memLoad b.cpu.external 0x62a9e0 16 = 1) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 8 i b (AtRequest w e sig r i b) := by
  have cert := LoaderBoundary.Direction.Checked.NicExec.AttrReturn.accept (x := view b)
    host.pc host.sp host.bx host.cmd ok
  apply (StringStep.guarded (i := i) (sig := sig) he host.ready.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,fields,live,z,⟨y,test,out⟩,mt,fr⟩
  rw [out.ram,test.ram] at fr
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1.1
  have frame : Frame (Kept w) b.cpu.external c.cpu.external := by
    have written : Frame (Kept w) b.cpu.external (memStore b.cpu.external 0x123fd58 0x2099ce#64) :=
      Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp.2 ⟨lo,hi⟩)
    exact written.trans (fr.mono fun _ hp => hp.1)
  have ready := readyAfter host.ready quiet live (frame.mono fun _ => Kept.tables live.cpu.world)
  have regs : c.cpu.GPR = z.regs := mt.regs
  have call := requestCall host tail ready (mt.pc.trans out.pc) (by rw [regs,out.sp])
    (by rw [regs,out.di]) frame fr
  refine ⟨call,?_,?_,?_,?_,?_,?_,?_,host.saved.frame
    (frame.mono fun _ hp => Kept.outer live.cpu.world (.inl hp)),path,fields,frame⟩
  · rw [regs,out.si]
  · rw [regs,out.dx]
  · rw [regs,out.cx]
  · rw [regs,out.keep 5 (by decide) (by decide),test.keep 5 (by decide) (by decide)]
    exact host.bp
  · rw [regs,out.keep 3 (by decide) (by decide),test.keep 3 (by decide) (by decide)]
    exact host.bx
  · rw [regs,out.keep 12 (by decide) (by decide),test.keep 12 (by decide) (by decide)]
    exact host.base
  · rw [regs,out.keep 14 (by decide) (by decide),test.zero]

theorem AtRequest.early (out : AtRequest w e sig r i b j c)
    (ready : NicBar.Ready w e b) (idle : FlowCert.AdminIdle b.nic.dev)
    (cur : RunMac.Cursor w e sig model i b) (hist : NicAdmin.History w e sig model i b)
    (pc : PC.Before (traceWith e sig model) i)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    RunMac.Cursor w e sig model j c ∧ NicAdmin.History w e sig model j c ∧
      PC.Before (traceWith e sig model) j ∧ c.nic.dev = b.nic.dev ∧
      NicBar.AdminRegs c.nic.cfg c.cpu.external ∧ NicBar.AenqRegs c.nic.cfg c.cpu.external ∧
      Span e sig (RunMac.Admin e sig) i b j c :=
  NicAdmin.Submit.beforeDoorbell (out.path.map fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩)
    ready idle cur hist pc regs events

end Kernel.Proofs.Direct.NicExec.AttrReturn
