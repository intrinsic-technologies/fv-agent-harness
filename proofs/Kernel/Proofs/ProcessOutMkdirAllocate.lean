import Kernel.Proofs.ProcessOutMkdirWalk
import Kernel.Proofs.VisitMkdirFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.Paths
open SlotModel.FsRun.Paths.VisitMkdir
open RunGuardCold.Fresh (SegEnd)
open ProcessRun (Regs)
open ProcessFiles
open Direct.FsRun.Paths (OtherRecords)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k n i : Nat} {x : View} {Q : View → Prop}
  {m : Ram} {rs : Regs}

theorem copy (base : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (path : Resume.PlanCost e sig (ClearFrameTick w e sig i) n k a
      (fun _ => SlotModel.HighCert.KernelResult (fun _ => False) w e a Q)) :
    Resume.PlanCost e sig (Step w e sig) n k a (fun j b =>
      SegEnd w e sig base k a j b ∧ restricted w b.cpu.external ∧
      Span e sig (FrameStep (OtherRecords i)) k a j b ∧ ∃ y, Q y ∧ Matches y (view b)) := by
  refine (path.history.map (Q := Step w e sig) fun _ _ _ _ _ hit =>
    ⟨hit.1.2,.inl hit.1.1⟩).weaken ?_
  rintro j b ⟨span,_,rd,ks,keep,data,y,post,rel,_⟩
  have copy := span.map (Q := Resolve.CopyTick w e sig)
    fun _ _ _ _ _ hit => Resolve.copyKept hit.1.1.1.1
  have trace := copy.map (Q := SlotModel.HighCert.KernelTrace (fun _ => False) (fun _ _ => False) w e sig)
    fun _ _ _ _ _ hit => hit.1.1
  have tables := SlotModel.HighCert.KernelTrace.tables trace
  have back : Direct.HighCert.Backing a.cpu.external b.cpu.external :=
    trace.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev _ hit p hp => hit.trace.present (prev p hp)
  have hb := copy.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ prev _ hit => hit.1.1.retain prev
  refine ⟨⟨FamilyFiles.resolveTicks base hw hm copy (.zero _ _),rd.toReady,ks,keep,data,
    back,tables,?_,?_,?_⟩,hb,span.map (fun _ _ _ _ _ hit => hit.2),y,post,rel.direct⟩
  · intro old
    exact ⟨old.holes.slot keep.tables,old.installed.frame tables.fields,
      fun p hp => back p (old.trap p hp),fun p hp => back p (old.nmi p hp),
      fun t p hp => back p (old.slots t p hp)⟩
  · intro old
    exact trace.fold (UserRun.Prior sig) old fun _ _ _ _ _ _ hit => hit.prior
  · exact fun old => Trap.MxKeeps.along copy (fun hit => hit.1.2.2.2) old

omit [Kernel.Proofs.NetworkConfig] in
private theorem sizeAtReply {d : PlatformState} {dst : Ram} {u : View} {v : Addr}
    (hi : i < 256) (z : inoSize dst i = 0) (out : PathReturn rs v dst u)
    (same : Matches u (view d)) : inoSize d.cpu.external i = 0 := by
  have := inodeAddr_bounds hi
  have off : (inodeAddr i + 8).toNat = (inodeAddr i).toNat + 8 :=
    fieldAddr_toNat hi (c := 8) (by decide)
  have area : Inside Inputs (inodeAddr i + 8) 8 :=
    ⟨by omega,by omega,fun _ _ _ => Direct.FsRun.Records.input ⟨by omega,by omega⟩⟩
  change memLoad (view d).ram (inodeAddr i + 8) 64 = 0
  rw [same.mem.load (n := 64) area,out.ram]
  exact z

theorem finish (h : MkdirCleared m i x) (mt : Matches x (view a))
    (lo : 4 ≤ i) (hi : i < 256) (free : inoId m i = 0)
    (safe : 3 ≤ parentWord m) (par : mkdirParentOk m) (ex : MkdirExit rs m)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧
      inoSize c.cpu.external i = 0 ∧ Span e sig (FrameStep (OtherRecords i)) k a l c) := by
  have start := walk (k := k) (P := MkdirOutside.Field i 28) base handler rd ks hm mt
    (MkdirOutside.prepare h hi) (input hi (by decide)) (fun pre fr => beforeLink lo hi h pre fr)
  suffices ∃ r, Resume.PlanCost e sig (Step w e sig) (6+4+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧
      inoSize c.cpu.external i = 0 ∧ Span e sig (FrameStep (OtherRecords i)) k a l c) by
    obtain ⟨r,run⟩ := this
    exact ⟨6+4+r,run⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro j b ⟨_,first,mem,fr₁,y,⟨pc,written⟩,rel⟩
  obtain ⟨cost,dst,names,code⟩ := MkdirOutside.publish written pc hi
  change Frame (nameOutside i) (mkdirHeader x.ram i) dst at names
  have exit := h.exit hi (mkdirWrites hi names) ex
  have effect := clearedEffectF h (by omega) hi free par names
  have next := walk (k := j) (P := MkdirOutside.Field i 24) base handler first.ready first.kernel
    mem rel code (input hi (by decide)) (by
      intro u v pre fr
      rw [written.ram] at pre
      exact afterParent lo hi h safe pre fr)
  refine ⟨3+cost+15,next.bind (m := 15) ?_⟩
  rintro l c ⟨_,second,mem',fr₂,z,named,rel'⟩
  have ret := Kernel.Proofs.OutMkdirScan.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.MkdirNamed.returned
    named exit
  refine (records (k := l) base handler second.ready second.kernel mem' rel' ret).weaken ?_
  rintro t d ⟨_,last,_,fr₃,u,out,same⟩
  have zero := (h.zeros hi (mkdirWrites hi names)).1
  have earlier := fr₁.map (Q := FrameStep (OtherRecords i))
    fun _ _ _ _ _ hit => Frame.mono hit fun _ => Or.inl
  have later := fr₂.map (Q := FrameStep (OtherRecords i))
    fun _ _ _ _ _ hit => Frame.mono hit fun _ => Or.inl
  exact ⟨(first.trans second).trans last,resultActual
    (resultF out (mkdirCode_nonblocking _) effect) same,sizeAtReply hi zero out same,
    (earlier.trans later).trans (fr₃.map fun _ _ _ _ _ hit => Frame.mono hit fun _ h => h.1)⟩

theorem allocate (clear : ClearFrames) (h : MkdirFill m i x) (mt : Matches x (view a))
    (lo : 4 ≤ i) (hi : i < 256) (free : inoId m i = 0)
    (safe : 3 ≤ parentWord m) (par : mkdirParentOk m) (ex : MkdirExit rs m)
    (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.HighCert.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (Step w e sig) cost k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Surviving e sig k a l c) := by
  have zero : Direct.Fill.value (view a) = 0 := by
    unfold Direct.Fill.value
    rw [mt.regs]
    exact h.value
  have vacant : inoId (view a).ram i = 0 := by
    have := inodeAddr_bounds hi
    have area : Inside Inputs (inodeAddr i) 8 :=
      ⟨by omega,by omega,fun p l u => Direct.FsRun.Records.input ⟨by omega,by omega⟩⟩
    unfold inoId
    rw [mt.mem.load (n := 64) area,h.ram,
      read_past _ _ _ _ _ (by unfold Separate; simp only [BitVec.reduceToNat]; omega)]
    exact free
  have plan := clear (k := k) handler rd ks (h.actual mt) (by decide) (by decide) zero lo hi vacant
  have start := copy base rd.world hm plan
  suffices ∃ r, Resume.PlanCost e sig (Step w e sig) (Direct.Fill.cost 8296+r) k a (fun l c =>
      SegEnd w e sig base k a l c ∧ PathResultF rs m (view c) ∧ Surviving e sig k a l c) by
    obtain ⟨r,run⟩ := this
    exact ⟨Direct.Fill.cost 8296+r,run⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro j b ⟨first,mem,frames,y,post,rel⟩
  obtain ⟨r,rest⟩ := finish (k := j) (h.cleared mt post) rel lo hi free safe par ex
    base handler first.ready first.kernel mem
  refine ⟨r,rest.weaken ?_⟩
  rintro t d ⟨last,out,empty,after⟩
  refine ⟨first.trans last,out,?_⟩
  intro p hp live
  have ne : p ≠ i := by rintro rfl; exact live empty
  exact another (frames.trans after) hi hp ne

end Kernel.Proofs.Direct.ProcessOutside.Mkdir
