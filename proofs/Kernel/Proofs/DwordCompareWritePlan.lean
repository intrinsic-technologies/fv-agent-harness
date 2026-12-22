import Kernel.Proofs.DwordCompareWriteChoice
import Kernel.Proofs.HighCertKernelPlan
import Kernel.Proofs.SlotModelHandlers

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables SameChannels)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i p : Fin 16} {s ret v : Addr} {x y : View} {b c : PlatformState}
  {n t : Nat} {Q : View → Prop} {J : Addr → UInt8 → Prop} {m r u : Ram}

structure Arrived (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) (Q : View → Prop)
    (c : PlatformState) : Prop where
  result : HighCert.KernelResult (fun _ => False) w e b Q c
  keep : Direct.HighCert.Backing b.cpu.external c.cpu.external

theorem schedule (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e b)
    (state : KernelState b) (safe : Direct.HighCert.Protects w J)
    (run : HighCert.Guarded w (fun _ => False) J n (view b) Q) :
    Resume.PlanCost e sig (HighCert.KernelSecure (fun _ => False) J w e sig) n t b
      (fun _ => Arrived w e b Q) := by
  apply (run.followKernel (i := t) (kernelHandler he) ready state (.refl _) (.refl _) safe
    (HighCert.policyBacking b.cpu.external Direct.HighCert.Policy.none)
    ⟨trivial,fun _ hp => hp⟩).weaken
  rintro _ c ⟨⟨_,keep⟩,res⟩
  exact ⟨res,keep⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem ABI.transfer (q : ABI x s ret v y) (rel : HighCert.Matches (fun _ => False) y (view c))
    (keep : Direct.HighCert.Backing x.ram c.cpu.external) :
    ABI x s ret v (view c) := by
  refine ⟨rel.pc.trans q.pc,?_,?_,?_,?_,?_,?_,?_,?_,keep⟩ <;> rw [rel.regs]
  · exact q.sp
  · exact q.ax
  · exact q.bx
  · exact q.bp
  · exact q.r12
  · exact q.r13
  · exact q.r14
  exact q.r15

omit [Kernel.Proofs.NetworkConfig] in
theorem channelsTrans (a : SameChannels m r) (d : SameChannels r u) : SameChannels m u :=
  ⟨fun i j => (a.fd i j).trans (d.fd i j),fun j => (a.refs j).trans (d.refs j),
    fun j => (a.kind j).trans (d.kind j),fun j => (a.obj j).trans (d.obj j),
    fun p => (a.used p).trans (d.used p)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem recordsMatch (rel : HighCert.Matches (fun _ => False) x y) : Frame Records x.ram y.ram :=
  rel.mem.mono fun _ hp => Direct.HighCert.Support.inputs _ (Direct.FsRun.Records.input hp)

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
