import Kernel.Proofs.UserCopyBoundedCycle
import Kernel.Proofs.UserCopyCaller

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open CopyGuard (Spill)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem frameBounds {s sp : Addr} {n : Nat} (lo : 0x1220010 ≤ s.toNat)
    (hi : s.toNat+(n+8) ≤ 0x123fff8) (atSp : sp = s + BitVec.ofNat 64 n)
    (stk : Inside SlotModel.Workspace s (n+8)) :
    Inside (Wide (Spill sp)) s (n+8) ∧ Inside (Workspace (Spill sp)) (s-16) 16 := by
  have ptr : sp.toNat = s.toNat+n := by rw [atSp,addr_sum _ _ (by omega)]
  have sub : (s-16).toNat+16 = s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  have bounded (p : Addr) (lower : (s-16).toNat ≤ p.toNat) (upper : p.toNat < sp.toNat) :
      Workspace (Spill sp) p := by
    refine ⟨.inr (.inl ⟨by omega,by omega⟩),?_,upper⟩
    change 0x1220000 ≤ p.toNat ∧ p.toNat < 0x1220000 + 0x20000
    omega
  refine ⟨⟨stk.1,stk.2.1,?_⟩,⟨by omega,by omega,?_⟩⟩
  · intro p l r
    exact ⟨stk.2.2 p l r,fun q eq => (bounded q (by omega) (by omega)).2⟩
  · exact fun p l r => bounded p l (by omega)

namespace UserCopy.Bulk
open Direct.UserCopy.Bulk (user journal Result Buffers)

theorem boundedRequest {m : Ram} {wr : Bool} {i : Fin 16} {va len s ret sp : Addr} {x : View}
    (h : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x) (atSp : x.regs[4] = sp) :
    Request (Spill sp) m wr i va len s ret x := by
  obtain ⟨frame,area⟩ := frameBounds (n := 72) h.lo h.hi (atSp.symm.trans h.sp) h.stack
  exact ⟨⟨h.pc,h.sp,frame,h.fetch,h.target⟩,h.procArg,h.start,h.size,h.data,h.frame,h.lo,h.hi,area⟩

theorem copy (m : Ram) (wr : Bool) (i : Fin 16) (va len sp : Addr) :
    ∃ n, ∀ {D J q s ret x}, SlotModel.UserCopy.Bulk.Request m wr i va len s ret x →
      x.regs[4] = sp →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
        Buffers SlotModel.HighCert.Writable D wr i (user (!wr) x) q len s x.ram) →
      (len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
        ∀ a v, journal wr x.ram i va q len.toNat a v → J a v) →
      HighCert.Track (Spill sp) D J n x (Result wr i va q len s ret x) := by
  by_cases ne : len = 0
  · refine ⟨32,?_⟩
    intro D J q s ret x h ptr _ _
    exact HighCert.Track.ofDirect ((empty ne (boundedRequest h ptr)).weaken fun _ p =>
      p.noCopy (by rw [Direct.UserCopy.Access.result,ite_eq_left ne]) (.inl ne))
  by_cases good : Direct.UserCopy.Access.result m wr i va len = 0
  · obtain ⟨n,run⟩ := success (W := Spill sp) ne good
    refine ⟨n,?_⟩
    intro D J q s ret x h ptr b log
    have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans good
    exact (run (boundedRequest h ptr) rfl (b ne good) (log ne good)).weaken fun _ p =>
      p.complete eq ne
  obtain ⟨n,run⟩ := rejected (W := Spill sp) good
  refine ⟨n,?_⟩
  intro D J q s ret x h ptr _ _
  have eq := (Direct.UserCopy.Access.result_frame h.frame wr va len).trans
    ((Direct.UserCopy.Access.result_cases m wr i va len).resolve_left good)
  exact HighCert.Track.ofDirect ((run (boundedRequest h ptr)).weaken fun _ p =>
    p.noCopy eq (.inr (by decide)))

end UserCopy.Bulk
end Kernel.Proofs.Direct.SlotModel.Bounded
