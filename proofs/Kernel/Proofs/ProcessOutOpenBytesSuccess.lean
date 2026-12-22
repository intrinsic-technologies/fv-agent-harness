import Kernel.Proofs.ProcessOutOpenBytesTruncate
import Kernel.Proofs.ProcessOutOpenBytesPublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Statement Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel SlotModel.FsRun SlotModel.FsRun.Open
open RunGuardCold.Fresh (SegEnd)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {k i words j : Nat} {x : View} {rs : Direct.ProcessRun.Regs}
  {p : Fin 16} {d : Fin 32}

theorem routePlan (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e7a) (sp : x.regs[4] = 0x123fed0)
    (base : x.regs[12] = BitVec.ofNat 64 (8296*i))
    (ino : x.regs[15].setWidth 32 = BitVec.ofNat 32 i) :
    ∃ cost, Tracked e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ v, Route.Ready x words i v ∧ Matches v (view c)) := by
  have tests := ScanJournal.Checked.SlotModel.FsRun.Open.Route.choose hi pc base
  refine Bytes.relStepP (b := b) handler rd kc mt (tests.mono Bytes.widen) ?_
  rintro l c y seg ⟨next,keep,ram⟩ rel
  have sp' := (keep 4 (by decide) (by decide)).trans sp
  have ax := keep 0 (by decide) (by decide)
  have bp := keep 5 (by decide) (by decide)
  have proc := keep 14 (by decide) (by decide)
  have flags := keep 3 (by decide) (by decide)
  by_cases cut : Route.Need x.ram i x.regs[3] x.regs[13]
  · rw [ite_eq_left cut] at next
    have arg : y.regs[15].setWidth 32 = BitVec.ofNat 32 i := by
      rw [keep 15 (by decide) (by decide),ino]
    have inv' : RamfsInv words y.ram := by rw [ram]; exact inv
    have cert := Open.Cut.Survive.run hi hw inv' next sp' arg
    have steps := Bytes.follow (k := l) (b := b) handler seg.ready seg.kernel rel cert
      ScanJournal.inp (fun _ h => .inl h) (by
        intro z back j hj nonempty q field
        have ne : j ≠ i := by
          intro same
          rw [same,back.effects.size] at nonempty
          exact nonempty rfl
        exact .inr ⟨j,hj,ne,field⟩)
    refine ⟨_,Tracked.weaken steps ?_⟩
    rintro l' c' ⟨rest,_,z,h,rel'⟩
    refine ⟨seg.trans rest,z,⟨h.pc,h.sp,h.file.trans ax,h.bp.trans bp,h.proc.trans proc,
      h.flags.trans flags,?_⟩,rel'⟩
    rw [ite_eq_left cut,← ram,← bp]
    exact h.effects
  · rw [ite_eq_right cut] at next
    exact ⟨0,Tracked.here ⟨seg,y,⟨next,sp',ax,bp,proc,flags,
      by rw [ite_eq_right cut]; exact ram⟩,rel⟩⟩

theorem successPlan (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (kc : SlotModel.KernelState a) (mt : Matches x (view a))
    (hi : i < 256) (hw : words ≤ 0x40000) (inv : RamfsInv words x.ram)
    (pc : x.pc = 0x203e3c) (sp : x.regs[4] = 0x123fed0) (bp : x.regs[5] = 0x123ff10)
    (proc : x.regs[14] = Direct.ProcessRun.entryAddr p)
    (ino : memLoad x.ram 0x123fee4 32 = BitVec.ofNat 32 i)
    (fd : x.regs[2] = BitVec.ofNat 64 d.val) (before : Saved rs x.ram)
    (selected : Mode.choice x = some j) :
    ∃ cost, Tracked e sig Step cost k a (fun l c =>
      SegEnd w e sig b k a l c ∧ ∃ v, Mode.Success rs x words i p d j v ∧ Matches v (view c)) := by
  have start := Kernel.Proofs.OutOpenBytes.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Mode.Lift.allocate
    hi pc sp bp ino
  rw [selected] at start
  refine Bytes.relStepP (b := b) handler rd kc mt start ?_
  rintro l c y seg h rel
  have hj : j < 128 := by
    obtain ⟨_,_,effect⟩ := h.effect
    exact (effect.selected j rfl).1
  have next : y.pc = 0x203e7a := h.pc
  have file : y.regs[0] = bump j := h.ax
  obtain ⟨cost,steps⟩ := routePlan (k := l) (b := b) handler seg.ready seg.kernel rel hi hw
    (h.inv hi inv) next h.sp h.base h.ino
  obtain ⟨tail,total⟩ := Tracked.bindVariable steps
    (S := fun l' c' => SegEnd w e sig b k a l' c' ∧ ∃ v,
      Mode.Success rs x words i p d j v ∧ Matches v (view c')) (by
    rintro l' c' ⟨rest,z,g,matchZ⟩
    have finish := Kernel.Proofs.OutOpenBytes.Kernel.Proofs.OutOpenReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Open.Publish.Lift.complete
      (j := ⟨j,hj⟩) (d := d) (p := p) g.pc g.sp (g.bp.trans (h.bp.trans bp))
      (g.proc.trans (h.proc.trans proc)) (g.file.trans file) ((g.fd hi).trans ((h.fd hi).trans fd))
      (g.saved hi (h.saved hi before))
    refine Bytes.relStepP (b := b) handler rest.ready rest.kernel matchZ finish ?_
    rintro l2 c2 v last result rel'
    exact ⟨0,Tracked.here ⟨(seg.trans rest).trans last,v,⟨y,h,hj,z,g,result⟩,rel'⟩⟩)
  exact ⟨cost+tail,total⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit.Bytes
