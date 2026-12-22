import Kernel.Proofs.ProcessOutMkdirTrack
import Kernel.Proofs.ProcessOutMkdirPermitted
import Kernel.Proofs.ProcessOutMkdirScan
import Kernel.Proofs.ProcessOutMkdirName

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (Widen)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Paths
open RunGuardCold.Fresh (SegEnd)
open ProcessFiles
open Direct.FsRun (Metadata Records)
open Direct.FsRun.Paths (OtherRecords otherInode)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k n l i : Nat} {x : View} {Q : View → Prop}
  {P : Addr → Prop} {m r s : Ram}

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j a c o => Update a.cpu.external c.cpu.external ∧ Resolve.CallTickS w e sig j a c o

theorem span (path : Span e sig (Step w e sig) k a l c) : Update a.cpu.external c.cpu.external :=
  path.fold (fun _ z => Update a.cpu.external z.cpu.external)
    ⟨fun _ _ _ _ _ => rfl,id⟩ fun _ _ _ _ prev _ hit => prev.trans hit.1

def FrameStep (P : Addr → Prop) : Check := fun _ a c _ => Frame P a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem whole (path : Span e sig (FrameStep Records) k a l c) (hi : i < 256) :
    Span e sig (InodeStep i) k a l c := by
  have := inodeAddr_bounds hi
  apply path.map
  intro _ _ _ _ _ hit p hp
  unfold Window at hp
  exact hit p ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem metadataSpan (path : Span e sig (FrameStep Metadata) k a l c) (hi : i < 256) :
    Span e sig (InodeStep i) k a l c := by
  have := inodeAddr_bounds hi
  apply path.map
  intro _ _ _ _ _ hit p hp
  unfold Window at hp
  exact hit p (.inr ⟨by omega,by omega⟩)

omit [Kernel.Proofs.NetworkConfig] in
theorem another {q : Nat} (path : Span e sig (FrameStep (OtherRecords i)) k a l c)
    (hi : i < 256) (hq : q < 256) (ne : q ≠ i) : Span e sig (InodeStep q) k a l c := by
  apply path.map
  intro _ _ _ _ _ hit p hp
  exact hit p ((otherInode hi hq ne).2.2 p hp.1 hp.2)

private theorem ordinary {o : StepObs} (tick : Avoid.OtherStep
    (fun p => Widen Journal.kept p ∨ P p) w e sig k a c o) :
    Resolve.WalkTickX w e sig k a c o := by
  exact ⟨⟨tick.1.1.mono (fun _ hp => .inl hp),tick.1.2⟩,tick.2⟩

theorem walk (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a))
    (cert : Avoid.OtherCert (fun p => Widen Journal.kept p ∨ P p) n x Q)
    (inp : ∀ p, P p → Inputs p)
    (update : ∀ {u v}, Frame P x.ram u → Frame P u v → Update u v) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ Span e sig (FrameStep P) k a j b ∧
      ∃ y, Q y ∧ Matches y (view b)) := by
  have path := Avoid.followOther (i := k) (P := fun p => Widen Journal.kept p ∨ P p)
    (fun p hp => hp.elim (Widen.input (fun _ => Journal.kept_input) p) (inp p))
    handler rd ks cert mt
  have full := SysTransition.costCarry (X := Step w e sig)
    (H := fun _ u => Frame P x.ram u.cpu.external) path (mt.mem.mono inp) (by
      intro _ _ _ _ _ hit prior
      have fr := hit.1.1.frame.mono (Q := P) fun _ => Or.inr
      exact ⟨⟨update prior fr,.inr (ordinary hit)⟩,prior.trans fr⟩)
  refine (full.history.map (Q := Step w e sig) fun _ _ _ _ _ hit => hit.2).weaken ?_
  rintro j b ⟨hist,_,⟨post,kernel,keep,data,mx,out⟩,_⟩
  have route := hist.map (Q := Resolve.WalkTick w e sig)
    fun _ _ _ _ _ hit => Resolve.walkKept (ordinary hit.1)
  have frames := hist.map (Q := FrameStep P)
    fun _ _ _ _ _ hit => hit.1.1.1.frame.mono fun _ => Or.inr
  have steps := route.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have ticks := route.map (Q := RunGuardCold.Fresh.Tick w e sig base)
    fun _ _ _ _ _ hit => FamilyFiles.walkFreshTick base rd.world hit
  have back : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    steps.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge hit p hp => SlotModel.HighCert.replayPresent edge hit.replays p (prev p hp)
  exact ⟨steps,⟨ticks,post,kernel,keep,data,back,UserRun.TableFrame.block steps,
    fun old => KernelChecked.memory steps rd post keep old,fun old => old.block steps,
    fun v => by rw [mx]; exact v⟩,Resolve.walkRestricted route hm,frames,out⟩

theorem records (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : Avoid.OtherCert (WithRecords Journal.kept) n x Q) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ Span e sig (FrameStep Records) k a j b ∧
      ∃ y, Q y ∧ Matches y (view b)) :=
  walk (P := Direct.FsRun.Records) base handler rd ks hm mt cert (fun _ => Direct.FsRun.Records.input)
    fun _ fr => recordStep fr

omit [Kernel.Proofs.NetworkConfig] in
theorem input {off : Nat} (hi : i < 256) (bound : off+4 ≤ 8296)
    (p : Addr) (hp : MkdirOutside.Field i off p) : Inputs p := by
  apply Direct.FsRun.Records.input
  rcases hp with other | field
  · exact other.1
  have := inodeAddr_bounds hi
  unfold Window at field
  unfold Direct.FsRun.Records
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem beforeLink (lo : 4 ≤ i) (hi : i < 256) (h : MkdirCleared m i x)
    (pre : Frame (MkdirOutside.Field i 28) x.ram r) (fr : Frame (MkdirOutside.Field i 28) r s) :
    Update r s := by
  refine Update.slot lo hi (fr.mono fun _ => Or.inl) ?_
  intro _ link
  have := inodeAddr_bounds hi
  have addr : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have eq : inoNlink s i = 0 := by
    refine ((pre.trans fr).load (a := inodeAddr i + 28) (n := 32) ?_).trans
      (h.zeroWord hi (by decide) (by omega) (by omega))
    exact ⟨by omega,by omega,fun _ _ _ => .inr ⟨by omega,by omega⟩⟩
  rw [eq] at link
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem afterParent (lo : 4 ≤ i) (hi : i < 256) (h : MkdirCleared m i x)
    (safe : 3 ≤ parentWord m)
    (pre : Frame (MkdirOutside.Field i 24) (ownerRam (identifiedRam x.ram i) i) r)
    (fr : Frame (MkdirOutside.Field i 24) r s) : Update r s := by
  refine Update.slot lo hi (fr.mono fun _ => Or.inl) ?_
  intro _ _
  have := inodeAddr_bounds hi
  have par : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  have link : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  have eq : inoParent s i = inoParent (ownerRam (identifiedRam x.ram i) i) i :=
    (pre.trans fr).load (a := inodeAddr i + 24) (n := 32) ⟨by omega,by omega,fun _ _ _ => .inr ⟨by omega,by omega⟩⟩
  have saved := h.parent hi (Frame.refl _)
  unfold inoParent mkdirHeader headerRam at saved
  rw [read_past _ _ _ _ _ (by unfold Separate; omega)] at saved
  rw [eq]
  unfold inoParent
  rw [saved]
  exact safe

end Kernel.Proofs.Direct.ProcessOutside.Mkdir
