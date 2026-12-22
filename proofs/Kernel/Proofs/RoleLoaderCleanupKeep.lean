import Kernel.Proofs.RunGuardRecurringReject
import Kernel.Proofs.ProcessRunActiveExit
import Kernel.Proofs.ProcessRunOrphans
import Kernel.Proofs.RoleLoaderMapFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.CleanupKeep
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun (Released OrphanEntry exit_room drop_frame outsideDrop)
open SlotModel.FaultDispatch (ExitStack OffExit)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

def Bytes (i : Fin 16) (p : Addr) : Prop :=
  Window 0x20d010 8 p ∨ ∃ v : Fin 16, v ≠ i ∧
    (Window (0x20d4e4 + 912*v.val) 4 p ∨ UserAlloc.brkArea v p)

abbrev Kept (i : Fin 16) (m n : Ram) : Prop := Frame (Bytes i) m n

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c u d : PlatformState} {i : Fin 16} {p a ret : Addr} {k l : Nat} {m n : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.bounds (hp : Bytes i p) :
    0x20d010 ≤ p.toNat ∧ p.toNat < 0x210a78 ∧
      (p.toNat < 0x20d018 ∨ ∃ v : Fin 16, v ≠ i ∧
        0x20d4e4 + 912*v.val ≤ p.toNat ∧ p.toNat < 0x20d508 + 912*v.val) := by
  rcases hp with root | ⟨v,ne,win⟩
  · unfold Window at root
    exact ⟨by omega,by omega,.inl (by omega)⟩
  · have := v.isLt
    unfold UserAlloc.brkArea Window at win
    exact ⟨by omega,by omega,.inr ⟨v,ne,by omega,by omega⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.input (hp : Bytes i p) : Inputs p := by
  rcases hp with root | ⟨v,_,win⟩
  · unfold Window at root
    exact .inr (.inr (.inl (by unfold inData; omega)))
  · have := v.isLt
    unfold UserAlloc.brkArea Window at win
    exact .inr (.inr (.inr (.inr (.inl (by unfold inBSS; omega)))))

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.records (hp : Bytes i p) : FsRun.Records p := by
  have := hp.bounds
  unfold FsRun.Records
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.restore (hp : Bytes i p) (s : Fin 16) : SlotModel.Schedule.OutsideRestore s p := by
  have := s.isLt
  unfold SlotModel.Schedule.OutsideRestore Schedule.OutsideTF Schedule.stackTF Window
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  obtain ⟨lo,hi,low | ⟨v,ne,a1,a2⟩⟩ := hp.bounds
  · omega
  · have := v.isLt
    rcases Nat.lt_trichotomy v.val s.val with lt | eq | gt <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.orphan (hp : Bytes i p) : SlotModel.ProcessRun.Orphan.fixed i p := by
  obtain ⟨lo,hi,low | ⟨v,ne,a1,a2⟩⟩ := hp.bounds
  · refine ⟨fun t => ?_,?_⟩
    all_goals unfold Window; omega
  · have := v.isLt
    have := i.isLt
    refine ⟨fun t => ?_,?_⟩
    · have := t.isLt
      unfold Window
      rcases Nat.lt_trichotomy v.val t.val with lt | eq | gt <;> omega
    · unfold Window
      rcases Nat.lt_trichotomy v.val i.val with lt | eq | gt <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.table (hp : Bytes i p) : SlotModel.FsRecovery.Close.OutsideTable i p := by
  obtain ⟨lo,hi,low | ⟨v,ne,a1,a2⟩⟩ := hp.bounds
  · unfold SlotModel.FsRecovery.Close.OutsideTable
    omega
  · have := v.isLt
    have := i.isLt
    unfold SlotModel.FsRecovery.Close.OutsideTable
    rcases Nat.lt_trichotomy v.val i.val with lt | eq | gt <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.drop (hp : Bytes i p) (ha : ExitStack a) :
    outsideDrop m i a p := by
  have h8 := ((exit_room ha).inode (by decide)).prev
  have := ha.lo
  have := ha.hi
  obtain ⟨lo,hi,low | ⟨v,ne,a1,a2⟩⟩ := hp.bounds
  · unfold outsideDrop Window
    refine ⟨?_,?_,?_⟩ <;> omega
  · have := v.isLt
    have := i.isLt
    have ne' : v.val ≠ i.val := fun h => ne (Fin.ext h)
    unfold outsideDrop Window
    refine ⟨?_,?_,?_⟩
    · rcases Nat.lt_or_gt_of_ne ne' with lt | gt <;> omega
    all_goals omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Bytes.exit (hp : Bytes i p) (ha : ExitStack a) : OffExit i a p := by
  have b16 := ha.bottom
  have := ha.lo
  have := ha.hi
  have keep := (RoleLoader.ImageKeep.low (i := i) (p := p) (by have := hp.bounds; omega)
    (by
      obtain ⟨lo,hi,low | ⟨v,ne,a1,a2⟩⟩ := hp.bounds
      · rw [UserMap.count_nat]; unfold Window; omega
      · have := v.isLt
        have := i.isLt
        rw [UserMap.count_nat]
        unfold Window
        rcases Nat.lt_trichotomy v.val i.val with lt | eq | gt <;> omega))
  refine ⟨hp.input,?_,keep.2.1,keep.2.2.1,?_,?_⟩
  all_goals
    unfold Window
    obtain ⟨lo,hi,low | ⟨v,ne,a1,a2⟩⟩ := hp.bounds <;> omega

theorem reject (ex : RejectedExit w e sig b i ret k x l y) :
    Kept i x.cpu.external y.cpu.external := by
  obtain ⟨z,bad,mt⟩ := ex.restore
  exact (rejectFrame bad mt).mono fun _ hp => ⟨hp.records,hp.restore i⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem released {v : View} (ha : ExitStack a) (h : Released (view x) i a ret v) :
    Kept i x.cpu.external v.ram := by
  obtain ⟨t,handles,small,dir⟩ := h.trace
  have room := exit_room ha
  have st := SlotModel.FsRecovery.Close.Room.next (n := 72) room
  have stack := (room.inode (by decide)).prev
  have prev := (st.inode (by decide)).prev
  have := ha.lo
  have := ha.hi
  have close : Kept i x.cpu.external (SlotModel.ProcessRun.closeRam (view x) a) :=
    (SlotModel.ProcessRun.close_frame ha (view x)).mono fun _ hp => by
      have := hp.bounds
      unfold Window
      omega
  have sweep : Kept i (SlotModel.ProcessRun.closeRam (view x) a) t.ram :=
    (handles.effect.frame st).mono fun _ hp =>
      SlotModel.FsRecovery.Close.fixed_low st hp.table (by have := hp.bounds; omega)
  have drop : Kept i t.ram (SlotModel.ProcessRun.dropCwd t.ram i a) :=
    (drop_frame room small).mono fun _ hp => hp.drop ha
  have inode : Kept i (SlotModel.ProcessRun.dropCwd t.ram i a) v.ram :=
    (dir.effect.frame small (st.inode (by decide))).mono fun _ hp => by
      have := hp.bounds
      unfold FsRecovery.Inode.Fixed
      omega
  exact ((close.trans sweep).trans drop).trans inode

theorem release (ha : ExitStack a) (entry : OrphanEntry w e i a ret y z) :
    Kept i y.cpu.external z.cpu.external := by
  obtain ⟨c,atc,clean⟩ := entry.cleanup
  obtain ⟨v,rel,mt⟩ := atc.release
  exact ((released ha rel).trans (mt.mem.mono fun _ hp => hp.input)).trans
    (clean.effect.frame.mono fun _ hp => hp.exit ha)

omit [Kernel.Proofs.NetworkConfig] in
theorem orphan {code : BitVec 32}
    (mem : Frame Inputs (SlotModel.ProcessRun.Orphan.result z.cpu.external i code) u.cpu.external)
    (pop : Frame Inputs u.cpu.external d.cpu.external) :
    Kept i z.cpu.external d.cpu.external :=
  (((SlotModel.ProcessRun.Orphan.result_fixed z.cpu.external i code).mono
    fun _ hp => hp.orphan).trans (mem.mono fun _ hp => hp.input)).trans
    (pop.mono fun _ hp => hp.input)

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.root (keep : Kept i m n) (old : WordAt m 0x20d010 0x1a00000) :
    WordAt n 0x20d010 0x1a00000 := by
  refine old.frame keep ?_
  intro u hu
  left
  unfold Window
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.cwd (keep : Kept i m n) {v : Fin 16} (ne : v ≠ i) :
    memLoad n (ProcessRun.fieldAddr v 724) 32 = memLoad m (ProcessRun.fieldAddr v 724) 32 := by
  have pos := ProcessRun.field_nat v (off := 724) (by decide)
  have := v.isLt
  refine keep.load ⟨by omega,by omega,fun q lo hi => .inr ⟨v,ne,.inl ?_⟩⟩
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem transfer (root : WordAt x.cpu.external 0x20d010 0x1a00000)
    (dirs : ∀ v, Transport.live ProcessRun.lm x v →
      (memLoad x.cpu.external (ProcessRun.fieldAddr v 724) 32).toNat < 256)
    (keep : Kept i x.cpu.external d.cpu.external)
    (live : ∀ v, Transport.live ProcessRun.lm d v ↔ v ≠ i ∧ Transport.live ProcessRun.lm x v) :
    WordAt d.cpu.external 0x20d010 0x1a00000 ∧
      ∀ v, Transport.live ProcessRun.lm d v →
        (memLoad d.cpu.external (ProcessRun.fieldAddr v 724) 32).toNat < 256 := by
  refine ⟨keep.root root,fun v hv => ?_⟩
  obtain ⟨ne,old⟩ := (live v).1 hv
  rw [keep.cwd ne]
  exact dirs v old

end Kernel.Proofs.Direct.RunGuardCold.CleanupKeep
