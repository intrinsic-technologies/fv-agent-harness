import Kernel.Proofs.ProcessOutOpenBytesGuard
import Kernel.Proofs.ProcessOutMkdirFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k i : Nat} {x : View} {m : Ram}

theorem copyPool {c : PlatformState} {o : StepObs} (hw : valid w)
    (hit : Resolve.CopyTickS w e sig k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  have step := hit.1.1.1.1
  have miss : SlotModel.SysTransition.StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a :=
    fun p v mem hp => step.trace.journal mem (ProcessFiles.poolOutside hw hp).2
      (ProcessFiles.poolOutside hw hp).1.1
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame step.replays miss
  exact fr.trans (device_frame_on step.edge ret step.trace.dma
    (SlotModel.SysTransition.trace_bar step.trace) (Direct.HighCopy.PoolBacked.off_nic hw))

theorem clearPlan (clear : ClearFrames) (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e a) (seg : KernelState a)
    (hm : restricted w a.cpu.external) (h : OpenFill m i x) (mt : Matches x (view a))
    (lo : 4 ≤ i) (hi : i < 256) (free : inoId m i = 0) :
    Tracked e sig Step (Direct.Fill.cost 8296) k a (fun l c =>
      SegEnd w e sig b k a l c ∧ restricted w c.cpu.external ∧
      ∃ z, OpenCleared m i z ∧ Matches z (view c)) := by
  have zero : Direct.Fill.value (view a) = 0 := by
    unfold Direct.Fill.value
    rw [mt.regs]
    exact h.value
  have vacant : inoId (view a).ram i = 0 := by
    have bounds := inodeAddr_bounds hi
    have inside : Inside Inputs (inodeAddr i) 8 :=
      ⟨by omega,by omega,fun _ _ _ => SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩)⟩
    unfold inoId
    rw [mt.mem.load (n := 64) inside,h.ram]
    rw [read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega),
        read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact free
  have path := clear (k := k) handler ready seg (h.actual mt) (by decide) (by decide) zero lo hi vacant
  refine (path.history.map (Q := Step) fun _ _ _ _ _ hit => hit.1.1.1.1.1.1.priv.1).weaken ?_
  rintro j c ⟨route,_,rd,ks,keep,data,y,post,rel,_⟩
  have copy := route.map (Q := Resolve.CopyTick w e sig)
    fun _ _ _ _ _ hit => Resolve.copyKept hit.1.1.1.1
  have trace := copy.map (Q := SlotModel.HighCert.KernelTrace (fun _ => False) (fun _ _ => False) w e sig)
    fun _ _ _ _ _ hit => hit.1.1
  have tables := SlotModel.HighCert.KernelTrace.tables trace
  have back : Direct.HighCert.Backing a.cpu.external c.cpu.external :=
    trace.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev _ hit p hp => hit.trace.present (prev p hp)
  have hc := copy.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ prev _ hit => hit.1.1.retain prev
  have zeroed := h.cleared mt hi post
  have size : inoSize y.ram i = 0 := (zeroed.zeros hi (Frame.refl _)).1
  refine ⟨⟨⟨FamilyFiles.resolveTicks b ready.world hm copy (.zero _ _),rd.toReady,ks,keep,data,
    back,tables,?_,?_,?_⟩,hc,y,zeroed,rel.direct⟩,?_⟩
  · intro old
    exact ⟨old.holes.slot keep.tables,old.installed.frame tables.fields,
      fun p hp => back p (old.trap p hp),fun p hp => back p (old.nmi p hp),
      fun t p hp => back p (old.slots t p hp)⟩
  · intro old
    exact trace.fold (UserRun.Prior sig) old fun _ _ _ _ _ _ hit => hit.prior
  · exact fun old => SlotModel.Trap.MxKeeps.along copy (fun hit => hit.1.2.2.2) old
  · intro u pos
    have ne : u.val ≠ i := by
      intro same
      exact useSize rel.direct pos (by rw [same,size])
    refine route.map ?_
    intro _ _ _ _ _ hit
    exact merge (hit.2.mono fun _ => dataOther u.isLt hi ne) (copyPool ready.world hit.1.1)

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
