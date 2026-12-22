import Kernel.Proofs.SysTransitionReadPublic
import Kernel.Proofs.SlotStackPublicCopy
import Kernel.Proofs.FsRunReadLoop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
variable {x y z u v : View} {s ret d a vaddr : Addr} {i k n : Nat}

theorem public_copyTameP (hw : valid w) (args : HighCopy.Args s 0x203403 (x.regs[2]+bump k) vaddr n z)
    (dst : Destination x i s d) (fit : k+n ≤ length x i) (span : PoolSpan w vaddr a n)
    (pool : Direct.HighCopy.PoolBacked x.ram)
    (keep : ∀ p, (peek x.ram p).isSome → (peek z.ram p).isSome)
    (log : Stores J d (length x i)) (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (dlow : d.toNat + length x i ≤ 0x62a980)
    (lo : 0x1220000 ≤ s.toNat) (hi : s.toNat + 16 ≤ 0x1240000) :
    HighCert.ATrackTP w C K D J (Direct.HighCopy.cost n) z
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
  refine HighCert.ATrackTP.journal_outside (StackCopy.HighCopy.memcpy_tameP call
    (Direct.HighCopy.high_stable span.high) (dst.stable fit)
    (fun j hj b _ => log.sub k n fit j hj b) (fun _ j hj => pool_private span j hj) ?_ ?_ kfree
    (Direct.HighCert.safePool hw span).offKey ((dst.offKey hw).sub k n fit) lo hi)
  · intro _ j hj
    apply SysTransition.low_private
    have e1 : (d + bump k).toNat = d.toNat + k := addr_sum _ _ (by omega)
    have e2 : (d + bump k + bump j).toNat = (d + bump k).toNat + j := addr_sum _ _ (by omega)
    omega
  · intro j hj
    rw [BitVec.add_assoc,bump_add]
    exact kAway (k+j) (by omega)

theorem public_transferTameP (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i))
    (h : Located x i s ret d k y) (nz : block x i k ≠ 0)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (dlow : d.toNat + length x i ≤ 0x62a980) :
    HighCert.ATrackTP w C K D J (12 + Direct.HighCopy.cost (part x i k)) y
      (Moved x i s ret d k 0x203403) := by
  have span := h.span src.bound src.ordinary src.fs src.key nz
  have lo := st.lo
  have hi := st.hi
  refine (HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.copy_call st h dst src.base nz) kfree).bind fun u c => ?_
  refine (public_copyTameP (D := D) hw (c.copy st) dst (part_bounds h.more).2.2 span src.pool
    (c.keep h) log kfree kAway dlow lo (by omega)).weaken ?_
  intro z cp
  exact c.complete h st dst cp.pc cp.sp cp.regs cp.frame cp.keep
    (copied_bytes c h st dst span nz cp.copied)

theorem public_fillTameP (st : Stack s) (dst : Destination x i s d)
    (h : Located x i s ret d k y)
    (zero : block x i k = 0) (c : Called x i k s y 0x206ef0 0 0x20344d u)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (dlow : d.toNat + length x i ≤ 0x62a980) :
    HighCert.ATrackTP w C K D J (Direct.Fill.cost (part x i k)) u
      (Moved x i s ret d k 0x20344d) := by
  have fit := (part_bounds h.more).2.2
  have lo := st.lo
  have hi := st.hi
  have above := dst.above
  rcases dst.region with ⟨ptr,area⟩ | ⟨_,high⟩
  · have args : Fill.Caller s 0x20344d (d+bump k) (part x i k) u :=
      ⟨c.pc_eq,c.sp,c.dstReg.trans (congrArg (· + bump k) ptr),c.nReg,
        fun _ => area.sub k _ fit,st.inner,fun _ => dst.spill fit,by decide,c.fetch⟩
    have e1 : (d + bump k).toNat = d.toNat + k := addr_sum _ _ (by omega)
    have es : u.regs[4] - 8#64 = s := by
      rw [c.sp]
      exact BitVec.add_sub_cancel s 8
    refine (Fill.run_keepTameP args lo (by omega) (fun _ => by omega) (fun _ => by omega)
      (fun j hj => ?_) (fun j hj => ?_)).weaken ?_
    · rw [es]
      intro hk
      have e := addr_sum s j (by omega)
      exact kfree _ hk ⟨by omega,by omega⟩
    · rw [BitVec.add_assoc,bump_add]
      exact kAway (k+j) (by omega)
    · rintro z ⟨out,keep⟩
      exact c.fill_post h st dst zero out.pc out.sp out.regs out.frame keep out.filled
  · exfalso
    omega

theorem public_moveTameP (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i))
    (h : Located x i s ret d k y)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (dlow : d.toNat + length x i ≤ 0x62a980) :
    HighCert.ATrackTP w C K D J (moveCost x i k) y (Moved x i s ret d k 0x203403) := by
  by_cases zero : block x i k = 0
  · rw [moveCost,ite_eq_left zero,Nat.add_assoc]
    refine (HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.fill_call st h zero) kfree).bind fun _ c => ?_
    exact (public_fillTameP st dst h zero c kfree kAway dlow).bind fun _ p =>
      HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.fill_return p) kfree
  · rw [moveCost,ite_eq_right zero]
    exact public_transferTameP hw src st dst log h zero kfree kAway dlow

theorem public_iterationTameP (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i))
    (h : Loop x i s ret d k y)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (dlow : d.toNat + length x i ≤ 0x62a980) :
    HighCert.ATrackTP w C K D J (15 + moveCost x i k + 3) y
      (Cursor x i s ret d (k+part x i k)) := by
  rw [Nat.add_assoc]
  refine (HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.locate h src.bound st dst src.fs) kfree).bind
    fun _ loc => ?_
  exact (public_moveTameP hw src st dst log loc kfree kAway dlow).bind fun _ cp =>
    HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.advance cp) kfree

theorem public_walkTameP (hw : valid w) (src : Source w x i) (st : Stack s)
    (dst : Destination x i s d) (log : Stores J d (length x i)) (low : ret.toNat < 2^30)
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (dlow : d.toNat + length x i ≤ 0x62a980)
    (fuel : Nat) (bound : length x i ≤ k + fuel) (h : Cursor x i s ret d k y) :
    HighCert.ATrackTP w C K D J (walkCost x i fuel k) y (Post x i s ret d) := by
  induction fuel generalizing k y with
  | zero =>
    rw [walkCost]
    exact HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.Cursor.end_read h (by omega) st low) kfree
  | succ fuel ih =>
    rw [walkCost]
    by_cases more : k < length x i
    · rw [ite_eq_left more]
      have positive := (part_bounds more).1
      refine (public_iterationTameP hw src st dst log (h.loop more) kfree kAway dlow).bind
        fun _ next => ?_
      exact ih (k := k+part x i k) (by omega) next
    · rw [ite_eq_right more]
      exact HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.Cursor.end_read h more st low) kfree

theorem public_readTameP (hw : valid w) (src : Source w x i) (st : Stack s)
    (pc : x.pc = 0x203380) (sp : x.regs[4] = s+72)
    (arg : x.regs[7].setWidth 32 = BitVec.ofNat 32 i)
    (low : ret.toNat < 2^30) (target : memLoad x.ram (s+72) 64 = ret)
    (dest : 0 < length x i → Destination x i s d ∧ Stores J d (length x i))
    (kfree : ∀ p, K p → ¬ StackCopy.KStack p)
    (kAway : ∀ j, j < length x i → ¬ K (d + bump j)) (dlow : d.toNat + length x i ≤ 0x62a980) :
    HighCert.ATrackTP w C K D J (cost x i) x (Post x i s ret d) := by
  unfold cost
  refine (HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.open_file st src.bound pc sp arg) kfree).bind fun _ v => ?_
  by_cases zero : length x i = 0
  · rw [ite_eq_left zero]
    exact HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.empty v st low target zero) kfree
  · rw [ite_eq_right zero]
    obtain ⟨dst,log⟩ := dest (by omega)
    refine (HighCert.ATrackTP.ofStack (Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.begin_loop (d := d) v st target (by omega)) kfree).bind
      fun _ h => ?_
    exact public_walkTameP hw src st dst log low kfree kAway dlow (length x i) (by omega) h.cursor

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
