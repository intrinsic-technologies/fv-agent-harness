import Kernel.Proofs.AssemblyExecStages
import Kernel.Proofs.FamilyExecSlotTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem sourceStageS {i : Fin 16} {rs : Direct.ProcessRun.Regs} {j n : Nat} {a : PlatformState}
    {m : Ram} {z : View} (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (h : AtSource rs m z)
    (ino : memLoad m 0x123fedc 32 = BitVec.ofNat 32 n) (small : n < 256)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external) :
    Resume.PlanCost e sig (ExecTickS w e sig) 10 j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ y, AtValidate rs m n y ∧ Direct.Matches y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) :=
  segStageS he sel back (TailFramed.sourceCall h ino small) mt stable

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (ExecClosed)
open SlotModel.HighCert (ExecTickS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View}

open Kernel.Proofs.KernelObjects.ElfLoader (negEnoexec elfSrcSize)
variable {m : Ram} {y : View}

theorem afterValidateS (he : EnvValid c6iMetalLayout e)
    (route : ExecRoute i (view a) u) (sel : Selected w e i c)
    (back : FlowCert.DmaBacked c.cpu.external)
    (small : n < 256) (other : n ≠ 2) (h : AtValidate u.regs m n z)
    (args : ExecArgs m) (fr : Frame PreKept (execStack u.regs u.ram) m)
    (out : ProcRecovery.Validate.ExecReturned u.regs z y) (mt : Direct.Matches y (view c))
    (stable : Frame (Resume.StableByte w) y.ram c.cpu.external) :
    Resume.PlanCost e sig (ExecTickS w e sig) 3 k c (PreDecision w e i u) := by
  have kept := validateKept h out fr
  rcases out.result with ok | refused
  · refine (SlotModel.HighCert.segStageS he sel back (TailFramed.validateOk out.returned ok) mt stable).weaken ?_
    rintro _ _ ⟨next,dma,x,cut,mx,_⟩
    obtain ⟨ready,src⟩ := cutActual route cut kept (validateArgs h out args)
      (out.valid ok) (validateSourceKept small h out) mx
    rw [← cut.ram] at kept
    exact ⟨next,dma,.inr ⟨ready,⟨n,src,other⟩,kept.trans (mx.mem.mono fun _ hp => hp.1)⟩⟩
  · have nz : y.regs[0] ≠ 0 := by rw [refused]; decide
    have saved := (savedOfKept kept).words (routeCaller route).2
    refine (SlotModel.HighCert.segStageS he sel back (TailFramed.validateFailK out.returned nz saved)
      mt stable).weaken ?_
    rintro _ _ ⟨next,dma,x,⟨fail,eq,_⟩,mx,_⟩
    exact ⟨next,dma,.inl ⟨x,_,mx,fail,by rw [refused]; decide,by rw [eq]; exact kept⟩⟩

theorem runValidateS (mem : restricted w c.cpu.external) (he : EnvValid c6iMetalLayout e)
    (route : ExecRoute i (view a) u) (slot : i ≠ 0) (sel : Selected w e i c)
    (back : FlowCert.DmaBacked c.cpu.external)
    (mt : Direct.Matches z (view c)) (stable : Frame (Resume.StableByte w) z.ram c.cpu.external)
    (small : n < 256) (other : n ≠ 2) (h : AtValidate u.regs m n z)
    (args : ExecArgs m) (fr : Frame PreKept (execStack u.regs u.ram) m)
    (src : ∀ y : View, y.ram = z.ram → SlotModel.FsRun.Read.Source w y n)
    (size : elfSrcSize z.ram 0x123fec0 = inoSize z.ram n) :
    Resume.PlanCost e sig (PreCheckS i w e sig) (ProcRecovery.Validate.validateCost z n + 3)
      k c (PreDecision w e i u) := by
  have hw := sel.ready.world
  have high := LoaderBoundary.Matches.toHigh hw (.ofStable hw mt stable) stable
  have run := sel.validatePhysS (k := k) (sig := sig) he back high stable h src size
  apply (validationCarry mem sel slot run).bind (m := 3)
  rintro l d ⟨⟨_,_,_,_,y,out,my,sy⟩,next,dma⟩
  exact (afterValidateS (k := l) (sig := sig) he route next dma small other h args fr out
    my.direct sy).map fun _ _ _ _ _ step => .inl step

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
