import Kernel.Proofs.RoleLoaderExecInodePhys
import Kernel.Proofs.NicAdminMacCopySlot
import Kernel.Proofs.FamilyExecSlotZero
import Kernel.Proofs.SysTransitionReadBodyRxSource
import Kernel.Proofs.FamilyVmPhysMapTrack

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Layout
open Kernel.Proofs.Direct.SlotModel.UserCopy.Bulk (slotStores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

section Track
variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {x y z u v : View} {s ret d a vaddr : Addr} {i k n : Nat}

theorem pool_service (span : PoolSpan w vaddr a n) (j : Nat) (hj : j < n) :
    ¬ ForkTame.ServiceByte (a + bump j) := by
  intro hit
  have b : 47 * 2^30 ≤ (c6iMetalLayout.slotBase 0).toNat := (c6iMetalLayout_slotBounds 0).1
  have stop := span.stop
  have e : (a + bump j).toNat = a.toNat + j := addr_sum _ _ (by omega)
  change (c6iMetalLayout.slotBase 0).toNat ≤ (a + bump j).toNat ∧
    (a + bump j).toNat < (c6iMetalLayout.slotBase 0).toNat + c6iMetalLayout.slotSize 0 at hit
  omega

theorem public_copyTameSH (hw : valid w) (args : HighCopy.Args s 0x203403 (x.regs[2]+bump k) vaddr n z)
    (dst : Destination x i s d) (fit : k+n ≤ length x i) (span : PoolSpan w vaddr a n)
    (pool : Direct.HighCopy.PoolBacked x.ram)
    (keep : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome)
    (log : Stores J d (length x i)) (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (offD : C → ∀ j, j < length x i → ¬ ForkTame.ServiceByte (d + bump j))
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackS w C K D J (Direct.HighCopy.cost n) z
      (Direct.HighCopy.Post s 0x203403 (x.regs[2]+bump k) (d+bump k) a n z) := by
  have sep : Separate s 8 a n := by
    have lo := span.start
    have hi := span.stop
    have := args.stack.1
    unfold Separate
    omega
  have call : HighCopy.Caller s 0x203403 (x.regs[2]+bump k) (d+bump k) vaddr a n z :=
    ⟨args,fun _ => (pool.keep keep).span span,fun _ => (dst.area.keep keep).sub k n fit,
      fun _ => sep,fun _ => dst.spill fit,fun _ => dst.buffers span fit⟩
  have above := dst.above
  refine HighCert.ATrackS.journal_outside (StackCopy.HighCopy.memcpy_tameS call
    (Direct.HighCopy.high_stable span.high) (dst.stable fit)
    (fun j hj b _ => log.sub k n fit j hj b) (fun _ j hj => pool_service span j hj) ?_ ?_ kfree
    (Direct.HighCert.safePool hw span).offKey ((dst.offKey hw).sub k n fit) lo hi)
  · intro c j hj
    rw [BitVec.add_assoc,bump_add]
    exact offD c (k+j) (by omega)
  · intro j hj
    rw [BitVec.add_assoc,bump_add]
    exact kAway (k+j) (by omega)

theorem public_transferTameSH (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i))
    (h : Located x i s ret d k y) (nz : block x i k ≠ 0)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (offD : C → ∀ j, j < length x i → ¬ ForkTame.ServiceByte (d + bump j)) :
    HighCert.ATrackS w C K D J (12 + Direct.HighCopy.cost (part x i k)) y
      (Moved x i s ret d k 0x203403) := by
  have span := h.span src.bound src.ordinary src.fs src.key nz
  have lo := st.lo
  have hi := st.hi
  refine (HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.copy_call st h dst src.base nz) kfree).bind fun u c => ?_
  refine (public_copyTameSH (D := D) hw (c.copy st) dst (part_bounds h.more).2.2 span src.pool
    (c.keep h) log kfree kAway offD lo (by omega)).weaken ?_
  intro z cp
  exact c.complete h st dst cp.pc cp.sp cp.regs cp.frame cp.keep
    (copied_bytes c h st dst span nz cp.copied)

theorem public_fillTameSH (hw : valid w) (st : Stack s) (dst : Destination x i s d)
    (log : Stores J d (length x i)) (h : Located x i s ret d k y)
    (zero : block x i k = 0) (c : Called x i k s y 0x206ef0 0 0x20344d u)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (offD : C → ∀ j, j < length x i → ¬ ForkTame.ServiceByte (d + bump j))
    (dhigh : 47 * 2^30 ≤ d.toNat) :
    HighCert.ATrackS w C K D J (Direct.Fill.cost (part x i k)) u
      (Moved x i s ret d k 0x20344d) := by
  have fit := (part_bounds h.more).2.2
  have lo := st.lo
  have hi := st.hi
  have above := dst.above
  rcases dst.region with ⟨ptr,area⟩ | ⟨high,_⟩
  · exfalso
    have := area.1
    omega
  · have args : SlotModel.HighCopy.FillCaller s 0x20344d (x.regs[2]+bump k) (d+bump k)
        (part x i k) u :=
      ⟨c.pc_eq,c.sp,c.dstReg,c.nReg,fun _ => high.sub _ _ fit,
        ((dst.area.keep (c.keep h)).sub _ _ fit).present,st.inner,by decide,c.fetch⟩
    refine (StackCopy.HighCopy.memset_tameS args (fun cc j hj => ?_) (fun j hj => ?_) kfree
      ((dst.offKey hw).sub k _ fit) (fun l hl => (log.sub k _ fit l hl _).resolve_left ?_) lo (by omega)).weaken ?_
    · rw [BitVec.add_assoc,bump_add]
      exact offD cc (k+j) (by omega)
    · rw [BitVec.add_assoc,bump_add]
      exact kAway (k+j) (by omega)
    · intro ws
      have bd := Workspace.bounds ws
      have hh := high.hi
      have e1 : (d + bump k).toNat = d.toNat + k := addr_sum _ _ (by omega)
      have e2 : (d + bump k + bump l).toNat = (d + bump k).toNat + l := addr_sum _ _ (by omega)
      omega
    · intro z out
      exact c.fill_post h st dst zero out.pc out.sp out.regs out.frame out.keep out.filled

theorem public_moveTameSH (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i))
    (h : Located x i s ret d k y)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (offD : C → ∀ j, j < length x i → ¬ ForkTame.ServiceByte (d + bump j))
    (dhigh : 47 * 2^30 ≤ d.toNat) :
    HighCert.ATrackS w C K D J (moveCost x i k) y (Moved x i s ret d k 0x203403) := by
  by_cases zero : block x i k = 0
  · rw [moveCost,ite_eq_left zero,Nat.add_assoc]
    refine (HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.fill_call st h zero) kfree).bind fun _ c => ?_
    exact (public_fillTameSH hw st dst log h zero c kfree kAway offD dhigh).bind fun _ p =>
      HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.fill_return p) kfree
  · rw [moveCost,ite_eq_right zero]
    exact public_transferTameSH hw src st dst log h zero kfree kAway offD

theorem public_iterationTameSH (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i))
    (h : Loop x i s ret d k y)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (offD : C → ∀ j, j < length x i → ¬ ForkTame.ServiceByte (d + bump j))
    (dhigh : 47 * 2^30 ≤ d.toNat) :
    HighCert.ATrackS w C K D J (15 + moveCost x i k + 3) y
      (Cursor x i s ret d (k+part x i k)) := by
  rw [Nat.add_assoc]
  refine (HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.locate h src.bound st dst src.fs) kfree).bind
    fun _ loc => ?_
  exact (public_moveTameSH hw src st dst log loc kfree kAway offD dhigh).bind fun _ cp =>
    HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.advance cp) kfree

theorem public_walkTameSH (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i)) (low : ret.toNat < 2^30)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (offD : C → ∀ j, j < length x i → ¬ ForkTame.ServiceByte (d + bump j))
    (dhigh : 47 * 2^30 ≤ d.toNat)
    (fuel : Nat) (bound : length x i ≤ k + fuel) (h : Cursor x i s ret d k y) :
    HighCert.ATrackS w C K D J (walkCost x i fuel k) y (Post x i s ret d) := by
  induction fuel generalizing k y with
  | zero =>
    rw [walkCost]
    exact HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.Cursor.end_read h (by omega) st low) kfree
  | succ fuel ih =>
    rw [walkCost]
    by_cases more : k < length x i
    · rw [ite_eq_left more]
      have positive := (part_bounds more).1
      refine (public_iterationTameSH hw src st dst log (h.loop more) kfree kAway offD dhigh).bind
        fun _ next => ?_
      exact ih (k := k+part x i k) (by omega) next
    · rw [ite_eq_right more]
      exact HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.Cursor.end_read h more st low) kfree

theorem public_readTameSH (hw : valid w) (src : Source w x i) (st : Stack s)
    (pc : x.pc = 0x203380) (sp : x.regs[4] = s+72)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (low : ret.toNat < 2^30) (target : memLoad x.ram (s+72) 64 = ret)
    (dest : 0 < length x i → Destination x i s d ∧ Stores J d (length x i))
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (offD : C → ∀ j, j < length x i → ¬ ForkTame.ServiceByte (d + bump j))
    (dhigh : 47 * 2^30 ≤ d.toNat) :
    HighCert.ATrackS w C K D J (cost x i) x (Post x i s ret d) := by
  unfold cost
  refine (HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.open_file st src.bound pc sp arg) kfree).bind fun _ v => ?_
  by_cases zero : length x i = 0
  · rw [ite_eq_left zero]
    exact HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.empty v st low target zero) kfree
  · rw [ite_eq_right zero]
    obtain ⟨dst,log⟩ := dest (by omega)
    refine (HighCert.ATrackS.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.begin_loop (d := d) v st target (by omega)) kfree).bind
      fun _ h => ?_
    exact public_walkTameSH hw src st dst log low kfree kAway offD dhigh (length x i) (by omega) h.cursor

end Track

section Slot
variable {w : InitialWorld} {D K : Addr → Prop} {x : View} {i : Nat} {p : Fin 16} {d : Addr}

theorem public_read_elf_loadS (kf : Direct.ProcRecovery.Load.KFit p K) (hw : valid w) (src : Source w x i)
    (pc : x.pc = 0x203380) (sp : x.regs[4] = 0x123fdc8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (target : memLoad x.ram 0x123fdc8 64 = 0x20644b)
    (ptr : x.regs[2] = Direct.HighCopy.kva d)
    (start : (c6iMetalLayout.slotBase p).toNat ≤ d.toNat)
    (stop : d.toNat + x.regs[1].toNat ≤
      (c6iMetalLayout.slotBase p).toNat + c6iMetalLayout.slotSize p)
    (back : UserRun.SlotBacked x.ram p)
    (fit : x.regs[6].toNat + x.regs[1].toNat ≤ (inoSize x.ram i).toNat) :
    HighCert.ATrackS w (p ≠ 0) K D (slotStores true p) (cost x i) x
      (fun z => Post x i 0x123fd80 0x20644b d z ∧ z.regs[0] = x.regs[1]) := by
  have st : Stack 0x123fd80 := ⟨by decide,by decide⟩
  have dst := Destination.elf_slot (i := i) st ptr start stop back
  have inSlot : ∀ l, l < length x i → (c6iMetalLayout.slotRange p).contains (d+bump l) := by
    intro l hl
    have len := length_request x i
    have high := dst.area.hi
    change (c6iMetalLayout.slotBase p).toNat ≤ (d+bump l).toNat ∧
      (d+bump l).toNat < (c6iMetalLayout.slotBase p).toNat + c6iMetalLayout.slotSize p
    unfold bump
    rw [addr_sum _ _ (by omega)]
    omega
  have log : Stores (slotStores true p) d (length x i) := by
    intro l hl _
    right
    exact ⟨rfl,inSlot l hl⟩
  refine (public_readTameSH (ret := 0x20644b) hw src st pc sp arg (by decide) target
    (fun _ => ⟨dst,log⟩) kf.stack
    (fun j hj => kf.slot _ (inSlot j hj))
    (fun ne j hj => HighCert.slotNotService ne (inSlot j hj))
    (Nat.le_trans (c6iMetalLayout_slotBounds p).1 start)).weaken ?_
  exact fun _ h => ⟨h,h.exact_count fit⟩

theorem public_read_emptyS (kf : Direct.ProcRecovery.Load.KFit p K) (hw : valid w) (src : Source w x i)
    (pc : x.pc = 0x203380) (sp : x.regs[4] = 0x123fdc8)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (target : memLoad x.ram 0x123fdc8 64 = 0x20644b)
    (start : (c6iMetalLayout.slotBase p).toNat ≤ d.toNat) (zero : length x i = 0) :
    HighCert.ATrackS w (p ≠ 0) K D (slotStores true p) (cost x i) x
      (fun z => Post x i 0x123fd80 0x20644b d z ∧ z.regs[0] = 0) := by
  have st : Stack 0x123fd80 := ⟨by decide,by decide⟩
  refine (public_readTameSH (ret := 0x20644b) hw src st pc sp arg (by decide) target
    (fun hl => absurd hl (by omega)) kf.stack
    (fun j hj => absurd hj (by omega)) (fun _ j hj => absurd hj (by omega))
    (Nat.le_trans (c6iMetalLayout_slotBounds p).1 start)).weaken ?_
  exact fun _ h => ⟨h,by rw [h.ax,zero]; rfl⟩

end Slot

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
