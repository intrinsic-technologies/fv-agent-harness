import Kernel.Proofs.ProcessFilePoolRenameMove
import Kernel.Proofs.ProcessFilePoolRemoveWalk

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.RenameBytes.Pool
open SlotModel.FsRun.Paths.Remove (FileStep)
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees.ProcessView.Files (Inode)
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Registry.PC
open SlotModel SlotModel.FsRun SlotModel.FsRun.Resolve
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {sel : Selection}
  {a b c : PlatformState} {k l j n : Nat} {x : View} {Q : View → Prop}
  {m r : Ram} {o : StepObs}

theorem followMove (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : Code sel n x Q) :
    Resume.PlanCost e sig FileStep n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ Frames e sig sel k a j b ∧ ∃ y, Q y ∧ Matches y (view b)) := by
  have path := Avoid.followOther (i := k) (input (sel := sel)) handler rd ks cert mt
  refine (path.history.map (Q := FileStep) fun _ _ _ _ _ hit =>
    ⟨hit.1.1.kernel.priv.1,hit.1.1.frame.mono fun _ hp => .inl (.inl (.inr hp))⟩).weaken ?_
  rintro j b ⟨span,_,post,kernel,keep,data,mx,out⟩
  have route := span.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walk hit
  have steps := route.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have ticks := route.map (Q := RunGuardCold.Fresh.Tick w e sig base)
    fun _ _ _ _ _ hit => FamilyFiles.walkFreshTick base rd.world hit
  have back : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    steps.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge hit p hp => SlotModel.HighCert.replayPresent edge hit.replays p (prev p hp)
  refine ⟨steps,⟨ticks,post,kernel,keep,data,back,UserRun.TableFrame.block steps,
    fun old => KernelChecked.memory steps rd post keep old,fun old => old.block steps,
    fun v => by rw [mx]; exact v⟩,walkRestricted route hm,?_,out⟩
  intro u ok
  exact span.map fun _ _ _ _ _ hit =>
    region u (hit.1.1.frame.mono fun _ field => .inr ⟨u,ok,field⟩)
      (PutKeptIntact.poolStep rd.world hit)

theorem quietMove (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : ResolveWalk.Cert n x Q) :
    Resume.PlanCost e sig FileStep n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ Frames e sig every k a j b ∧ ∃ y, Q y ∧ Matches y (view b)) :=
  followMove base handler rd ks hm mt (cert.mono subset)

omit [Kernel.Proofs.NetworkConfig] in
theorem actualMove {rs : Direct.ProcessRun.Regs} (out : ResultOfMove rs m sel x) (mt : Matches x (view a))
    (frames : Frames e sig sel k b j a) : Frames e sig (occupied a.cpu.external) k b j a := by
  intro u nz
  apply frames u
  apply out.2 u
  have eq := sameId (x := view a) (m := x.ram) (mt.mem.mono (input (sel := every))) u
  exact nz.imp_right fun live h => live (eq.trans h)

end Kernel.Proofs.Direct.ProcessOutside.RenameBytes.Pool
