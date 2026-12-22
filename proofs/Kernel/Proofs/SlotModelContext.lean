import Kernel.Proofs.SlotModelLive
import Kernel.Proofs.SysTransitionEntry
import Kernel.Proofs.UserStateAccess

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Segments (b : PlatformState) : Prop where
  cs : b.cpu.CS.selector = 8
  loadedCS : DescriptorRead.loaded b.cpu.CS 8 0x00af9b000000ffff = kcs
  ss : b.cpu.SS.selector = 16
  loadedSS : DescriptorRead.loaded b.cpu.SS 16 0x00cf93000000ffff = DescriptorRead.kss
  valid : b.cpu.SS.descriptor_valid = some true

structure Kept (b c : PlatformState) : Prop where
  regs : UserState.Preserves b.cpu c.cpu
  tables : Frame Protected b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {t : BusCpu} {eff : Effect}

theorem Segments.kernel (cs : b.cpu.CS = kcs) (ss : b.cpu.SS = DescriptorRead.kss) :
    Segments b := by
  constructor <;> first | (rw [cs]; rfl) | (rw [ss]; rfl)

theorem Segments.syscall (cs : b.cpu.CS = SysTransition.entryCS)
    (old : Segment) (ss : b.cpu.SS = SysTransition.entrySS old) : Segments b := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [cs]; rfl
  · rw [cs]; exact SysTransition.loaded_entryCS
  · rw [ss]; rfl
  · rw [ss]; exact SysTransition.loaded_entrySS old
  · rw [ss]; rfl

theorem Segments.transfer (h : Segments b) (cs : c.cpu.CS = b.cpu.CS)
    (ss : c.cpu.SS = b.cpu.SS) : Segments c :=
  ⟨cs ▸ h.cs,cs ▸ h.loadedCS,ss ▸ h.ss,ss ▸ h.loadedSS,ss ▸ h.valid⟩

theorem Segments.raise (h : Segments b) (s : Option AsyncSignal) : Segments (raiseSignal s b) := by
  rcases s with _ | (_ | _) <;> exact h.transfer rfl rfl

theorem Kept.refl (b : PlatformState) : Kept b b :=
  ⟨.refl _,.refl _⟩

theorem Kept.trans (h : Kept a b) (g : Kept b c) : Kept a c := by
  obtain ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂,a₁₃⟩,u,v,x,y,z,f⟩ := h.regs
  obtain ⟨⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉,b₁₀,b₁₁,b₁₂,b₁₃⟩,u',v',x',y',z',f'⟩ := g.regs
  exact ⟨⟨⟨b₁.trans a₁,b₂.trans a₂,b₃.trans a₃,b₄.trans a₄,b₅.trans a₅,b₆.trans a₆,
    b₇.trans a₇,b₈.trans a₈,b₉.trans a₉,b₁₀.trans a₁₀,b₁₁.trans a₁₁,b₁₂.trans a₁₂,b₁₃.trans a₁₃⟩,
    u'.trans u,v'.trans v,x'.trans x,y'.trans y,z'.trans z,f'.trans f⟩,h.tables.trans g.tables⟩

theorem Kept.root (h : Kept b c) : c.cpu.CR3 = b.cpu.CR3 :=
  h.regs.registers.2.1

theorem Kept.ofFixed (eq : fixedPart c.cpu = fixedPart b.cpu)
    (hf : Frame Protected b.cpu.external c.cpu.external) : Kept b c :=
  ⟨⟨⟨congrArg (·.CR0) eq,congrArg (·.CR3) eq,congrArg (·.CR4) eq,congrArg (·.XCR0) eq,
     congrArg (·.IA32_EFER) eq,congrArg (·.IA32_STAR) eq,congrArg (·.IA32_LSTAR) eq,
     congrArg (·.IA32_FMASK) eq,congrArg (·.GDTR) eq,congrArg (·.IDTR) eq,
     congrArg (·.TR) eq,congrArg (·.LDTR) eq,congrArg (·.DR7) eq⟩,
    congrArg (·.IA32_PAT) eq,congrArg (·.IA32_MTRR_DEF_TYPE) eq,congrArg (·.MTRR_Fixed) eq,
    congrArg (·.MTRR_Base) eq,congrArg (·.MTRR_Mask) eq,congrArg (·.FXSAVE_MXCSR_Mask) eq⟩,hf⟩

theorem Kept.raise (b : PlatformState) (s : Option AsyncSignal) : Kept b (raiseSignal s b) := by
  rcases s with _ | (_ | _) <;>
    exact ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      .refl _⟩

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem Issued.kept (issue : Issued e b t eff) (hw : valid w) (seg : Segments b)
    (svc : Nmi.LiveServiced w e b t c o) : Kept b c ∧ Segments c := by
  have eq := issue.fixed svc
  exact ⟨Kept.ofFixed eq (issue.tables hw svc),
    seg.transfer (congrArg (·.CS) eq) (congrArg (·.SS) eq)⟩

theorem Kept.resume (h : Ready w e b) (g : Ready w e c)
    (trip : Resume.RoundTrip w e sig i b d c o r)
    (mx : c.cpu.FXSAVE_MXCSR_Mask = b.cpu.FXSAVE_MXCSR_Mask) :
    Kept b c ∧ Matches (view b) (view c) := by
  obtain ⟨_,pc,regs,fl,_,_,_,_,_,_,_,sys⟩ := trip.restore.resumes
  have m := h.core.machine
  have n := g.core.machine
  have hf : Frame Inputs b.cpu.external c.cpu.external :=
    trip.restore.frame.mono fun _ => Inputs.stable h.world
  exact ⟨⟨⟨sys,n.pat.trans m.pat.symm,n.deft.trans m.deft.symm,n.fixed.trans m.fixed.symm,
    n.base.trans m.base.symm,n.mask.trans m.mask.symm,mx⟩,
    hf.mono fun _ hp => Inputs.tables hp.1⟩,
    pc,regs,flag_rf g.run.rf.1 h.run.rf.1 fl,hf⟩

end Kernel.Proofs.Direct.SlotModel
