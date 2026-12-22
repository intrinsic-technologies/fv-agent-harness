import Kernel.Proofs.ProcessOutMkdirTrack

namespace Kernel.Proofs.Direct.ProcessOutside.Mkdir
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.StackCopy (tameX_auto mxField_rfl)
open SlotModel.HighCert (ATrackS)
open Direct.Fill (Loop next value reversed extend)
open Direct.FsRun (Records)
open ProcessFiles
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {i j n : Nat} {x y : View} {s ret : Addr} {m : Ram} {Q : View → Prop}

theorem zeroByte (free : inoId m i = 0) (p : Addr) : inoId (memStore m p 0#8) i = 0 := by
  unfold inoId at *
  apply memLoad_eq_of_memByte (by decide)
  intro d hd
  change (peek (PhysicalMemory.write m (p + BitVec.ofNat 64 0) (storedByte 0#8 0))
    (inodeAddr i + BitVec.ofNat 64 d)).getD 0 = storedByte 0#64 d
  rw [peek_write]
  split
  · simp [storedByte]
  · have old := storedByte_memLoad m (inodeAddr i) (n := 64) d hd
    rw [free] at old
    exact old.symm

theorem clearStore (lo : 4 ≤ i) (hi : i < 256) (off : j < 8296) (free : inoId m i = 0) :
    Writes i m (memStore m (inodeAddr i + bump j) 0#8) := by
  have bounds := inodeAddr_bounds hi
  have addr : (inodeAddr i + bump j).toNat = (inodeAddr i).toNat + j := addr_sum _ _ (by omega)
  constructor
  · exact Update.store 0#8 hi addr (by omega)
      (.inl (by omega)) (.inl (by omega)) (fun _ _ used => (used (zeroByte free _)).elim)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp l u
  exact hp.2.1 ⟨by omega,by omega⟩

theorem quietFrame (h : Quiet w n x Q) :
    Quiet w n x (fun y => Q y ∧ Frame Records x.ram y.ram) := by
  induction h with
  | done post => exact .done ⟨post,.refl _⟩
  | @issue _ z _ _ op site eq g safe tame _ ih =>
    refine .issue site eq g safe tame fun t => (ih t).weaken ?_
    rintro y ⟨post,fr⟩
    exact ⟨post,(SlotModel.SysTransition.journalFrame (z := (op.eval z t).write) _
      (fun p v h keep => safe t p v h (.inr keep))).trans fr⟩
  | @memory _ z _ _ op site pub slot off eq g log safe tame _ ih =>
    refine .memory site pub slot off eq g log safe tame fun t => (ih t).weaken ?_
    rintro y ⟨post,fr⟩
    exact ⟨post,(SlotModel.SysTransition.journalFrame (z := (op.eval z t).write) _
      (fun p v h keep => safe t p v h (.inr keep))).trans fr⟩

private theorem branch (pc : y.pc = 0x206f0a)
    (post : Q {y with pc := if condHolds 5 (StatusFlags.ofRFLAGS y.flags)
      then 0x206f00 else 0x206f0c}) : Quiet w 1 y Q := by
  refine ATrackS.issueX SlotModel.Fill.ip206f0a pc ?_ (fun _ => PrepCopy.Pipe.silentOK)
    (tameX_auto SlotModel.Fill.ip206f0a rfl mxField_rfl rfl) fun _ => .done ?_
  · change _ → (y.pc + 2 + (0xf4#8).signExtend 64).toNat < 2^30
    rw [pc]
    exact fun _ => by decide
  · change Q {y with pc := if condHolds 5 (StatusFlags.ofRFLAGS y.flags)
      then y.pc + 2 + (0xf4#8).signExtend 64 else y.pc + 2}
    rw [pc,show (0x206f0a : Addr) + 2 + (0xf4#8).signExtend 64 = 0x206f00 by decide,
      show (0x206f0a : Addr) + 2 = 0x206f0c by decide]
    exact post

private theorem filledByte (pc : y.pc = 0x206f00) (ptr : y.regs[0] = inodeAddr i)
    (idx : y.regs[1] = bump j) (src : y.regs[6] = x.regs[6])
    (lo : 4 ≤ i) (hi : i < 256) (off : j < 8296) (free : inoId y.ram i = 0)
    (zero : value x = 0)
    (rest : Quiet w 3 ⟨0x206f04,y.regs,y.flags,
      memStore y.ram (inodeAddr i+bump j) (value x).toBitVec⟩ Q) : Steps w i 4 y Q := by
  have bounds := inodeAddr_bounds hi
  have addr : (inodeAddr i + bump j).toNat = (inodeAddr i).toNat + j := addr_sum _ _ (by omega)
  have away : ¬ SlotModel.StackCopy.PhysKeep (inodeAddr i + bump j) :=
    SlotModel.FsRun.Resolve.physOff (by omega) (.inl (by omega))
  rw [show (4 : Nat) = 3+1 from rfl,Steps]
  refine ATrackS.issueX SlotModel.Fill.ip206f00 pc ?_ (fun _ =>
    SlotModel.SysTransition.storeOK ?_) (tameX_auto SlotModel.Fill.ip206f00 rfl mxField_rfl rfl)
    fun _ => .done ?_
  · direct_regs [SlotModel.Form.store8X,ptr,idx]
    exact (SlotModel.FsRun.Paths.inodeArea hi).sub j 1 off
  · intro k hk
    have hk0 : k = 0 := by omega
    subst k
    direct_regs [SlotModel.Form.store8X,ptr,idx]
    simpa using away
  · direct_regs [SlotModel.Form.store8X,pc,ptr,idx,src]
    have step := clearStore lo hi off free
    rw [← show (value x).toBitVec = 0#8 by rw [zero]; rfl] at step
    exact ⟨step,quietSteps rest⟩

def Filling (x : View) (s : Addr) (i j : Nat) (y : View) : Prop :=
  Loop x s (inodeAddr i) 8296 j y ∧ inoId y.ram i = 0

set_option maxHeartbeats 2200000 in
theorem cycle (lo : 4 ≤ i) (hi : i < 256) (zero : value x = 0)
    (off : j < 8296) (st : Filling x s i j y) :
    Steps w i 4 y (Filling x s i (j+1)) := by
  obtain ⟨h,free⟩ := st
  have pc : y.pc = 0x206f00 := h.pc.trans (by simp [next,Nat.ne_of_lt off])
  have idx : y.regs[1] = bump j := h.index.trans (ite_eq_right (by decide))
  have src := h.regs 6 (by decide) (by decide)
  have bounds := inodeAddr_bounds hi
  apply filledByte pc h.ptr idx src lo hi off free zero
  unfold Filling
  generalize size : 8296 = n at h off ⊢
  refine ATrackS.issueX SlotModel.Fill.ip206f04 rfl ?_ (fun _ => PrepCopy.Pipe.silentOK)
    (tameX_auto SlotModel.Fill.ip206f04 rfl mxField_rfl rfl) fun _ => ?_
  all_goals try direct_regs [h.ptr,idx,h.len,src,bump_next]
  refine ATrackS.issueX SlotModel.Fill.ip206f07 rfl ?_ (fun _ => PrepCopy.Pipe.silentOK)
    (tameX_auto SlotModel.Fill.ip206f07 rfl mxField_rfl rfl) fun _ => ?_
  all_goals try direct_regs [Form.cmp64,h.ptr,idx,h.len,src,bump_next]
  refine branch rfl ?_
  direct_normalize
  obtain ⟨f,eq⟩ := h.flags
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,by omega,?_,?_⟩,?_⟩
  · exact reversed (i := j+1) (n := n) off (by omega)
  · simp [h.ptr]
  · simp [show n ≠ 0 by omega]
  · simp [h.len]
  · simp [h.sp]
  · intro k hk keep
    have ne : 1 ≠ k := fun e => keep (by simp [e])
    simp [ne]
    exact h.regs k hk keep
  · rw [eq,Form.overwrite]
    exact ⟨_,rfl⟩
  · intro _
    rw [eq,Form.overwrite]
  · exact extend (a := inodeAddr i) (f := fun _ => value x) (i := j) (by omega) h.filled
  · have addr : (inodeAddr i+bump j).toNat = (inodeAddr i).toNat+j := addr_sum _ _ (by omega)
    exact Frame.afterWrite _ (inodeAddr i+bump j) (value x).toBitVec h.frame (by omega)
      fun _ out l u => out (by unfold Window; omega)
  · change inoId (memStore y.ram (inodeAddr i+bump j) (value x).toBitVec) i = 0
    rw [zero]
    exact zeroByte free _

theorem loop (lo : 4 ≤ i) (hi : i < 256) (zero : value x = 0)
    (left : Nat) (count : j + left = 8296) (st : Filling x s i j y) :
    Steps w i (4*left) y (Filling x s i 8296) := by
  induction left generalizing j y with
  | zero =>
    have eq : j = 8296 := by omega
    subst j
    exact st
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (cycle lo hi zero (by omega : j < 8296) st).bind fun _ next => ih (by omega) next

open Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.Fill
  (entryTameP restoreTameP)

theorem clearSteps (call : SlotModel.Fill.Caller s ret (inodeAddr i) 8296 x)
    (low : 0x1220000 ≤ s.toNat) (top : s.toNat + 16 ≤ 0x1240000)
    (zero : value x = 0) (lo : 4 ≤ i) (hi : i < 256) (free : inoId x.ram i = 0) :
    Steps w i (Direct.Fill.cost 8296) x (Direct.Fill.Post s ret (inodeAddr i) 8296 x) := by
  have bounds := inodeAddr_bounds hi
  have direct := call.direct low top (fun _ => by omega) (fun _ => by omega)
  have saved : x.regs[4] - 8#64 = s := direct.saved
  have stackW : Inside SlotModel.Workspace (x.regs[4] - 8#64) 8 := by
    rw [saved]
    simpa [bump] using call.stack.sub 0 8 (by decide)
  have avoid : ∀ d, d < 8 → ¬ Keep (x.regs[4] - 8#64 + BitVec.ofNat 64 d) := by
    intro d hd
    rw [saved]
    have addr := addr_sum s d (by omega)
    rintro (h|h)
    · exact SlotModel.FsRun.Resolve.physOff (by omega) (.inr (by omega)) h
    · unfold Records at h
      omega
  have before : Quiet w (5+Direct.Fill.setup 8296) x (Loop x s (inodeAddr i) 8296 0) :=
    entryTameP direct stackW avoid
  refine (quietSteps (i := i) (quietFrame before)).bind (m := 4*8296+2) ?_
  rintro y ⟨start,fr⟩
  have vacant : inoId y.ram i = 0 := by
    have area : Inside Records (inodeAddr i) 8 :=
      ⟨by omega,by omega,fun _ _ _ => ⟨by omega,by omega⟩⟩
    exact (fr.load (n := 64) area).trans free
  refine (loop (w := w) (s := s) lo hi zero 8296 (Nat.zero_add _) ⟨start,vacant⟩).bind (m := 2) ?_
  intro z done
  exact quietSteps (restoreTameP direct done.1)

end Kernel.Proofs.Direct.ProcessOutside.Mkdir

namespace Kernel.Proofs.Direct.ProcessOutside
set_option autoImplicit false
set_option maxRecDepth 8192

variable [Kernel.Proofs.NetworkConfig]

theorem clearFrames : ClearFrames := by
  intro w e sig a k i s ret handler rd ks call low top zero lo hi free
  exact (Mkdir.clearSteps call low top zero lo hi free).plan handler rd ks

theorem clearPrefix : ClearPrefix := by
  intro w e sig a k i s ret handler rd ks call low top zero lo hi free
  exact (clearFrames (k := k) handler rd ks call low top zero lo hi free).map fun _ _ _ _ _ h => h.1

end Kernel.Proofs.Direct.ProcessOutside
