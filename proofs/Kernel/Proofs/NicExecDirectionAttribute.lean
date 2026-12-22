import Kernel.Proofs.NicExecDirectionBase
import Kernel.Proofs.NicExecQueueBranch
import Kernel.Proofs.RegistryPCMixed
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.NicExecProtectedCalls
import Kernel.Proofs.NicExecQueueReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.Attributes.run
end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Registry EntryRestore.Handoff
open NicAdmin.Probe (Branch)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b c : PlatformState} {cmd : ByteArray} {ret : Addr}

namespace Attributes

theorem stringPlan (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208e96) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0)
    (mac : b.cpu.GPR[0].setWidth 32 ≠ 0 → MacCompare.Equal b.cpu.external) :
    ∃ n, n ≤ 66 ∧
      Resume.PlanCost e sig (Registry.PC.protect (Guarded w e sig)) n i b (fun _ c => StringStep b c ∧ Exit w e b c) := by
  obtain ⟨n,le,cert⟩ := LoaderBoundary.Direction.Checked.NicExec.Attributes.run (x := view b) pc sp bp mac
  refine ⟨n,le,(StringStep.guarded (i := i) (sig := sig) he h.toReady cert.direction).history.weaken ?_⟩
  rintro j c ⟨path,_,step,live,y,out,hc,stable⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ g => g.1.1
  have frame : Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x123fe80 16 p)
      b.cpu.external c.cpu.external :=
    Frame.trans (out.frame.mono fun _ hp => hp.2) (stable.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  have regs : c.cpu.GPR = y.regs := hc.regs
  exact ⟨step,readyAfter h quiet live tables,hc.pc.trans out.pc,by rw [regs]; exact out.sp,
    by rw [regs]; exact out.bp,by rw [regs]; exact out.keep,frame⟩

end Attributes

namespace Queue

theorem entryString (plan : Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b
    (fun _ c => Entry w e cmd ret b c)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b
      (fun _ c => StringStep b c ∧ Entry w e cmd ret b c) := by
  apply plan.history.weaken
  rintro j c ⟨path,_,entry⟩
  have es := path.fold (fun _ x => x.cpu.ES = b.cpu.ES) rfl
    (fun _ _ _ _ prev _ q => (quietES q.1.1).trans prev)
  exact ⟨⟨es,congrArg dfBit entry.flags⟩,entry⟩

theorem firstCallString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208f24) (sp : b.cpu.GPR[4] = 0x123fe90)
    (bp : b.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 16 i b
      (fun _ c => StringStep b c ∧ Entry w e FlowCert.txCqBytes 0x208f91 b c) :=
  entryString (txCqProtected he h pc sp bp)

variable {dest testPC : Addr} {id : BitVec 16}

theorem advanceString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cert : LoaderBoundary.Direction.Guard n (view b) (fun y => y.pc = dest ∧ KeepsRegs [0] b.cpu.GPR y.regs ∧
      y.ram = b.cpu.external)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) n i b (fun _ c => StringStep b c ∧ Advance w e dest b c) := by
  apply (StringStep.guarded (sig := sig) (i := i) he h.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,step,live,y,⟨pc,keep,ram⟩,mt,frame⟩
  rw [ram] at frame
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.1.1
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    exact Inputs.stable h.cpu.world (Inputs.tables hp)
  have regs : c.cpu.GPR = y.regs := mt.regs
  exact ⟨step,readyAfter h quiet live tables,mt.pc.trans pc,by rw [regs]; exact keep,frame⟩

theorem branchString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (cert : LoaderBoundary.Direction.Guard 2 (view b) (Branch dest (view b))) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 i b (fun _ c => StringStep b c ∧ Advance w e dest b c) := by
  apply advanceString he h
  apply cert.weaken
  intro y out
  exact ⟨out.pc,by rw [out.regs]; exact KeepsRegs.refl _ _,out.ram⟩

theorem cqAdvanceString (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (bp : b.cpu.GPR[5] = 0x123ffd0) (ok : b.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.CqStack id b.cpu.external)
    (check : LoaderBoundary.Direction.Guard 2 (view b) (Branch (resultPC (view b) 0x208ed0 testPC) (view b)))
    (verify : ∀ {y : View}, y.pc = testPC → y.regs[5] = 0x123ffd0 →
      memLoad y.ram 0x123fee2 16 = 256 → LoaderBoundary.Direction.Guard 3 y (Depth dest y)) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 5 i b (fun _ c => StringStep b c ∧ Advance w e dest b c) := by
  apply advanceString he h
  have nz : (view b).regs[0].setWidth 32 ≠ 0 := ok
  rw [resultPC,ite_eq_right nz] at check
  refine check.bind (m := 3) ?_
  intro y result
  have base : y.regs[5] = 0x123ffd0 := by rw [result.regs]; exact bp
  have word : memLoad y.ram 0x123fee2 16 = 256 := by rw [result.ram]; exact reply.depth
  apply (verify result.pc base word).weaken
  intro z out
  refine ⟨out.pc,?_,out.ram.trans result.ram⟩
  rw [out.regs]
  have eq : b.cpu.GPR = y.regs := result.regs.symm
  rw [eq]
  exact keepId y 256

end Queue
end Kernel.Proofs.Direct.NicExec
