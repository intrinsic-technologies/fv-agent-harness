import Kernel.Proofs.ProcessOutRenameBytesPool
import Kernel.Proofs.ProcessOutRenameBytesRelease
import Kernel.Proofs.ProcessOutRenameBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.RenameBytes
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

def Priv : Check := fun _ a _ _ => a.cpu.CPL = 0
def Frames (e : PlatformEnv) (sig : SignalSchedule) (sel : Selection)
    (k : Nat) (a : PlatformState) (l : Nat) (b : PlatformState) : Prop :=
  ∀ u : Inode, sel u →
    Span e sig (fun _ c d _ => Frame (ProcessOutside.Rename.Region u) c.cpu.external d.cpu.external)
      k a l b

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {sel : Selection}
  {a b c : PlatformState} {k l j n : Nat} {x : View} {Q : View → Prop}
  {m r : Ram} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem Frames.join (front : Frames e sig every k a l b) (tail : Frames e sig sel l b j c) :
    Frames e sig sel k a j c :=
  fun u hu => (front u trivial).trans (tail u hu)

omit [Kernel.Proofs.NetworkConfig] in
theorem region (u : Inode) (fields : Frame (part u) m r)
    (pool : Frame c6iMetalLayout.ramfsPool.contains m r) :
    Frame (ProcessOutside.Rename.Region u) m r := by
  unfold part at fields
  rw [inodeAddr_toNat u.isLt] at fields
  rintro p (hd|blocks|data)
  · exact fields p (.inl hd)
  · exact fields p (.inr blocks)
  exact pool p data

theorem resolveFrames (hw : valid w) (path : Span e sig (ResolveTick w e sig) k a l b) :
    Frames e sig every k a l b := by
  intro u _
  exact path.map fun _ _ _ _ _ hit =>
    region u (hit.2.mono fun _ => metadata) (ResolveTick.pool hw hit)

theorem walk (hit : Avoid.OtherStep (kept sel Journal.kept) w e sig k a b o) :
    WalkTick w e sig k a b o := by
  exact walkKept ⟨⟨hit.1.1.mono fun _ hp => .inl hp,hit.1.2⟩,hit.2⟩

theorem follow (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : Code sel n x Q) :
    Resume.PlanCost e sig Priv n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ Frames e sig sel k a j b ∧ ∃ y, Q y ∧ Matches y (view b)) := by
  have path := Avoid.followOther (i := k) (input (sel := sel)) handler rd ks cert mt
  refine (path.history.map (Q := Priv) fun _ _ _ _ _ hit => hit.1.1.kernel.priv.1).weaken ?_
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

theorem quiet (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : ResolveWalk.Cert n x Q) :
    Resume.PlanCost e sig Priv n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ Frames e sig every k a j b ∧ ∃ y, Q y ∧ Matches y (view b)) :=
  follow base handler rd ks hm mt (cert.mono subset)

omit [Kernel.Proofs.NetworkConfig] in
theorem actual {rs : Direct.ProcessRun.Regs} (out : Returned rs m sel x) (mt : Matches x (view a))
    (frames : Frames e sig sel k b j a) : Frames e sig (present a.cpu.external) k b j a := by
  intro u nz
  apply frames u
  apply out.2 u
  have eq := size (x := view a) (m := x.ram) (mt.mem.mono (input (sel := every))) u
  exact fun h => nz (eq.trans h)

end Kernel.Proofs.Direct.ProcessOutside.RenameBytes
