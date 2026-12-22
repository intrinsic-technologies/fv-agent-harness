import Kernel.Proofs.ProcessFilePoolOpenGuard
import Kernel.Proofs.ProcessOutMkdirFrames

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Layout Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable [Kernel.Proofs.NetworkConfig]

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k i : Nat} {x : View} {m : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem otherHeader {p : Addr} (hi : i < 256) (h : ProcessFilePool.Headers p) :
    Direct.FsRun.Paths.OtherRecords i p := by
  have := inodeAddr_bounds hi
  have := Registry.file_bounds h.files
  unfold Direct.FsRun.Paths.OtherRecords Direct.FsRun.Records Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem otherField {p : Addr} {u : ProcessView.Files.Inode} (hi : i < 256)
    (ne : u.val ≠ i) (h : Field u p) : Direct.FsRun.Paths.OtherRecords i p := by
  have area := Direct.FsRun.Paths.otherInode hi u.isLt ne
  unfold Field Window at h
  exact area.2.2 p h.1 (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem apart {u : ProcessView.Files.Inode}
    (lo : 4 ≤ i) (vacant : inoId a.cpu.external i = 0)
    (live : ProcessFilePool.Present a u) : u.val ≠ i := by
  intro eq
  rcases live with root | nz
  · rw [root] at eq
    change 0 = i at eq
    omega
  rw [ProcessFiles.generation_read,eq] at nz
  exact nz vacant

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
  refine ⟨⟨⟨FamilyFiles.resolveTicks b ready.world hm copy (.zero _ _),rd.toReady,ks,keep,data,
    back,tables,?_,?_,?_⟩,hc,y,zeroed,rel.direct⟩,?_⟩
  · intro old
    exact ⟨old.holes.slot keep.tables,old.installed.frame tables.fields,
      fun p hp => back p (old.trap p hp),fun p hp => back p (old.nmi p hp),
      fun t p hp => back p (old.slots t p hp)⟩
  · intro old
    exact trace.fold (UserRun.Prior sig) old fun _ _ _ _ _ _ hit => hit.prior
  · exact fun old => SlotModel.Trap.MxKeeps.along copy (fun hit => hit.1.2.2.2) old
  · refine ⟨Held.headers route fun hit => hit.2.mono fun _ => otherHeader hi,?_⟩
    intro u live
    have ne := apart lo vacant live
    exact route.map fun _ _ _ _ _ hit =>
      sameField (hit.2.mono fun _ => otherField hi ne)

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Pool
