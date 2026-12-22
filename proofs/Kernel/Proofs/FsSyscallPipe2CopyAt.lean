import Kernel.Proofs.FsSyscallPipe2Copy
import Kernel.Proofs.NicAdminGetcwdRootCopy

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {i : Fin 16} {x u : View} {w : InitialWorld}

theorem copy_ramA (h : AtCopy i x) :
    (copyCalled x).ram = memStore x.ram 0x123fec8 (0x202de3 : Addr) := by
  unfold copyCalled
  rw [copy_sp h]

theorem copy_frameA (h : AtCopy i x) :
    Frame (fun p => ¬ Window 0x123fec8 8 p) x.ram (copyCalled x).ram := by
  rw [copy_ramA h]
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun p hp lo hi => by
    simp only [BitVec.reduceToNat] at lo hi
    exact hp (by unfold Window; omega)

theorem copyRequestA (h : AtCopy i x) (data : Direct.UserMap.LayoutWords x.ram) :
    UserCopy.Bulk.Request x.ram true i x.regs[6] 8 0x123fe80 0x202de3 (copyCalled x) := by
  have fr := copy_frameA h
  have e72 : (0x123fe80 : Addr) + 72 = 0x123fec8 := by decide
  refine ⟨⟨rfl,?_,?_,?_,by decide⟩,?_,?_,?_,data.frame (fr.mono ?_),fr.mono fun _ hp => (pages_low i hp).2,
    by decide,by decide⟩
  · simp [copyCalled,View.put,View.sp,View.reg,h.sp]
  · refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold SlotModel.Workspace
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · rw [e72,copy_ramA h]
    exact word64_at _ _ _
  · simp [copyCalled,View.put]
    exact h.proc
  · simp [Direct.UserCopy.Bulk.user,copyCalled,View.put]
  · simp [copyCalled,View.put]
    exact h.len
  · intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Window
    omega

theorem copyLowA (h : AtCopy i x) (tree : UserState.Tree x.ram i)
    (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram) :
    UserCopy.Bulk.Low i 0x123fed8 8 0x123fe80 (copyCalled x).ram := by
  have fr := copy_frameA h
  refine UserCopy.Bulk.Low.ofPresent (tree.frame (fr.mono fun _ hp => (pages_low i hp).2)) ?_ ?_
    (by decide) ?_ ?_
  · rw [copy_ramA h]
    intro p hp
    exact memStore_isSome _ _ _ p (backed p hp)
  · refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold SlotModel.Workspace
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · unfold Separate
    decide
  · rw [copy_ramA h]
    intro p hp
    exact memStore_isSome _ _ _ p (present p hp)

theorem outs_nat (k : Nat) (hk : k < 8) : ((0x123fed8 : Addr) + bump k).toNat = 0x123fed8 + k := by
  change (0x123fed8#64 + BitVec.ofNat 64 k).toNat = _
  rw [← BitVec.ofNat_add,addr_nat (by omega)]

theorem outs_public (k : Nat) (hk : k < (8 : Addr).toNat) :
    ¬ Kernel.Spec.PageTable.privatePage.contains ((0x123fed8 : Addr) + bump k) := by
  have hk8 : k < 8 := by simpa using hk
  intro hit
  have lo := (UserState.slot_high (UserRun.private_slot hit)).1
  rw [outs_nat k hk8] at lo
  omega

theorem outs_free (k : Nat) (hk : k < (8 : Addr).toNat) :
    ¬ SysTransition.ParkKeep ((0x123fed8 : Addr) + bump k) := by
  have hk8 : k < 8 := by simpa using hk
  have bk := outs_nat k hk8
  intro keep
  rcases keep with ⟨j,hj⟩ | hw | hw | ⟨i,hw⟩ | ⟨q,hw⟩
  · have := congrArg BitVec.toNat hj
    rw [bk,SysTransition.filter_nat] at this
    omega
  · unfold Window at hw
    rw [bk] at hw
    omega
  · unfold Window at hw
    rw [bk] at hw
    omega
  · have := i.isLt
    unfold Window at hw
    rw [bk] at hw
    omega
  · have := q.isLt
    rcases hw with hw | hw
    · unfold Window at hw
      rw [bk,SysTransition.pipe_nat] at hw
      omega
    · have := hw.bounds
      rw [bk] at this
      omega

theorem copyTrackP (hw : valid w) (h : AtCopy i x) (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram) :
    ∃ n, ∀ {C : Prop}, (C → i ≠ 0) →
      HighCert.ATrackTP w C SysTransition.ParkKeep (fun _ => False)
        (UserCopy.Bulk.slotStores true i) (1 + n) x
        (Direct.UserCopy.Bulk.Result true i x.regs[6] 0x123fed8 8 0x123fe80 0x202de3 (copyCalled x)) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTameP hw x.ram true i x.regs[6] 8
  refine ⟨n,?_⟩
  intro C ci
  refine (HighCert.ATrackTP.ofStack (callCopyK h) SysTransition.park_kstack).bind fun y hy => ?_
  subst hy
  have low := copyLowA h tree backed present
  have hu : Direct.UserCopy.Bulk.user (!true) (copyCalled x) = 0x123fed8 := by
    simp [Direct.UserCopy.Bulk.user,copyCalled,View.put]
    exact h.src
  apply ProcessRun.getcwdDropWorkspace
  refine run (copyRequestA h data) ?_ ?_ ci (fun _ => outs_public) SysTransition.park_kstack ?_
    outs_free (fun _ _ => low.offKey hw)
  · intro _ _
    rw [hu]
    exact low.buffers (fun _ => False) true
  · intro _ _
    exact low.journal fun _ a v c => ⟨rfl,c⟩
  · intro p hp
    have := hp.bounds
    omega

theorem stackInside {P : Addr → Prop}
    (area : ∀ p : Addr, 0x123fee8 ≤ p.toNat → p.toNat < 0x123ff20 → P p) (a : Addr)
    (lo : 0x123fee8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) : Inside P a 8 :=
  ⟨by omega,by omega,fun p l h => area p (by omega) (by omega)⟩

theorem words_frame {m m' : Ram} {P : Addr → Prop}
    (h : Direct.UserCopy.Words 0x123fee8 0x200cae u m) (fr : Frame P m m')
    (area : ∀ p : Addr, 0x123fee8 ≤ p.toNat → p.toNat < 0x123ff20 → P p) :
    Direct.UserCopy.Words 0x123fee8 0x200cae u m' :=
  ⟨(fr.load (n := 64) (stackInside area _ (by decide) (by decide))).trans h.bx,
    (fr.load (n := 64) (stackInside area _ (by decide) (by decide))).trans h.r12,
    (fr.load (n := 64) (stackInside area _ (by decide) (by decide))).trans h.r13,
    (fr.load (n := 64) (stackInside area _ (by decide) (by decide))).trans h.r14,
    (fr.load (n := 64) (stackInside area _ (by decide) (by decide))).trans h.r15,
    (fr.load (n := 64) (stackInside area _ (by decide) (by decide))).trans h.bp,
    (fr.load (n := 64) (stackInside area _ (by decide) (by decide))).trans h.target⟩

theorem copyReturnP (hw : valid w) (h : AtCopy i x) (data : Direct.UserMap.LayoutWords x.ram)
    (tree : UserState.Tree x.ram i) (backed : UserRun.SlotBacked x.ram i) (present : Present x.ram)
    (words : Direct.UserCopy.Words 0x123fee8 0x200cae u x.ram) :
    ∃ n, ∀ {C : Prop}, (C → i ≠ 0) →
      HighCert.ATrackTP w C SysTransition.ParkKeep (fun _ => False)
        (UserCopy.Bulk.slotStores true i) n x (fun z => ∃ y v,
          Direct.UserCopy.Bulk.Result true i x.regs[6] 0x123fed8 8 0x123fe80 0x202de3 (copyCalled x) y ∧
          KeepsRegs [4] y.regs v.regs ∧ v.ram = y.ram ∧
          Direct.UserCopy.Returned 0x123fee8 0x200cae u v z) := by
  obtain ⟨n,run⟩ := copyTrackP hw h data tree backed present
  refine ⟨1 + n + 9,fun ci => (run ci).bind fun y r => ?_⟩
  have sp : y.regs[4] = 0x123fed0 := r.sp.trans (by decide)
  have fr : Frame (fun p => ¬ Window 0x123fec8 8 p ∧ ¬ Direct.UserCopy.Bulk.scratch 0x123fe80 p ∧
      ¬ Direct.UserCopy.Bulk.dest true i 0x123fed8 (8 : Addr).toNat p) x.ram y.ram :=
    ((copy_frameA h).mono fun _ hp => hp.1).trans (r.frame.mono fun _ hp => hp.2)
  have wy := words_frame words fr fun p lo hi => ⟨fun w => by unfold Window at w; omega,
    fun s => by
      unfold Direct.UserCopy.Bulk.scratch Window at s
      rw [show ((0x123fe80 : Addr) - 16).toNat = 0x123fe70 from rfl] at s
      omega,
    fun d => by
      have c : (c6iMetalLayout.slotRange i).contains p := by
        simpa [Direct.UserCopy.Bulk.dest] using d
      have := Direct.UserCopy.Bulk.slot_high c
      omega⟩
  exact (HighCert.ATrackTP.ofStack (jumpEpilogueK r.pc sp wy) SysTransition.park_kstack).weaken
    fun z ⟨v,keep,ram,ret⟩ => ⟨y,v,r,keep,ram,ret⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
