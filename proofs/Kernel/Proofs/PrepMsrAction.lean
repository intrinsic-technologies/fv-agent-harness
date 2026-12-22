import Kernel.Proofs.PrepMsrProgress
import Kernel.Proofs.PrepCertRegisters
import Kernel.Proofs.PrepJoinStage

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepMsr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.GrubBoot PrepJoin
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

structure Ready (e : PlatformEnv) (hw : Hardware) (w : InitialWorld) (l : Loader)
    (orig : Ram) (start : GrubBoot.State) (pc : Addr) (r : Registers) (z : Stable)
    (s : GrubBoot.State) : Prop extends Progress w l orig start pc r z s where
  boundary : PrepCert.Boundary e hw s.cpu

structure Exit (e : PlatformEnv) (hw : Hardware) (w : InitialWorld) (l : Loader)
    (orig : Ram) (start t : GrubBoot.State) : Prop where
  boundary : PrepCert.Boundary e hw t.cpu
  safe : PrepPlan.Safe w l orig t
  context : PrepNmi.Context false t.cpu
  ip : t.cpu.RIP = 0x200335
  state : ∃ cpu, stablePart t.cpu = beforeFx cpu
  vector : VectorBound t.cpu
  rsp : t.cpu.GPR[4] = 0x1240000
  upper : Upper t.cpu.GPR
  image : t.cpu.GPR[7] = 0x20c040
  pci : t.pci = start.pci
  frame : Frame (fun p => ¬ PrepCert.Scratch p) start.cpu.external t.cpu.external
  df : DirectionFlagClear t.cpu.RFLAGS

variable {e : PlatformEnv} {hw : Hardware} {w : InitialWorld} {l : Loader} {orig : Ram}
variable {start s t : GrubBoot.State} {pc next : Addr} {r : Registers} {z : Stable}
variable {op : Form} {f : Registers → Registers}
variable {n : Nat} {guard : Registers → Prop} {put : Cpu → Cpu}

theorem Exit.backed (out : Exit e hw w l orig start t) {range : PhysRange}
    (h : Backed start.cpu.external range) : Backed t.cpu.external range := by
  intro p hp
  by_cases scratch : PrepCert.Scratch p
  · exact out.context.backed p scratch
  · change (peek t.cpu.external p).isSome
    rw [out.frame p scratch]
    exact h p hp

theorem Ready.exit (cur : Ready e hw w l orig start 0x200335 r z s)
    (out : Prepared r z) : Exit e hw w l orig start s := by
  obtain ⟨cpu,eq⟩ := out.state
  refine ⟨cur.boundary,cur.safe,cur.context,cur.ip,⟨cpu,cur.state.trans eq⟩,cur.vector,
    ?_,?_,?_,cur.pci,cur.frame,cur.df⟩
  · rw [cur.regs]
    exact out.rsp
  · rw [cur.regs]
    exact out.upper
  · rw [cur.regs]
    exact out.image

omit [Kernel.Proofs.NetworkConfig] in
theorem Regular.checked (reg : Regular op) : PrepCert.Verified op := by
  cases reg with
  | clearA | clearD => exact PrepCert.Form.xor32_ok _ rfl
  | setA v | setC v | setD v => exact PrepCert.Form.imm32_ok _ v (by decide)
  | lstar | fp => exact PrepCert.Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl
  | copy => exact PrepCert.Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl
  | high => exact PrepCert.Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem Setup.site (ins : Setup pc next op f) (reg : Regular op) : PrepCert.Site pc op := by
  refine ⟨reg.checked,?_,ins.code,ins.running,?_,?_,reg.df⟩
  · cases reg <;> exact PrepCert.Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)
  · cases reg with
    | clearA | clearD => exact ⟨2,.bits 1,fun _ => false,rfl⟩
    | setA _ | setC _ | setD _ => exact ⟨5,.pure,fun _ => false,rfl⟩
    | lstar | fp => exact ⟨7,.pure,fun _ => false,rfl⟩
    | copy => exact ⟨3,.pure,fun _ => false,rfl⟩
    | high => exact ⟨4,.bits 2,fun _ => false,rfl⟩
  · cases reg <;> prep_upper

theorem Control.boundary (site : Control pc n guard put) {x : Cpu}
    (h : PrepCert.Boundary e hw x) :
    PrepCert.Boundary e hw (put (finishStep (prepared x n))) := by
  have time := fun p k => site.core (h.atTime p k)
  have q := h.run
  cases site with
  | debug => exact h.advance rfl h.code (Frame.refl _)
  | msr m =>
    cases m <;> exact ⟨h.code,time,⟨rfl,q.active,q.sti,q.movss,q.singleStep,
      q.taskSwitch,q.breakpoint,q.busLock,q.tf,q.rf,q.repeatClear,q.msr⟩,
      h.aet,h.masked,h.free,h.vmx,h.event⟩

end Kernel.Proofs.Direct.PrepMsr
