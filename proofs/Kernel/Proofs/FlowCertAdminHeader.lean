import Kernel.Proofs.FlowCertPublishThrough

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open NicAdmin

structure AdminHeader (head : Nat) (cmd : ByteArray) (m n : Ram) : Prop where
  id : BusMemory.ValueAt n (Tx.adminSqEntryAddr head) (BitVec.ofNat 16 head)
  opcode : peek n (Tx.adminSqEntryAddr head + 2) = some cmd[2]!
  data : Frame AdminData m n

variable {head : Nat} {cmd : ByteArray} {m n r t : Ram}
variable {w : InitialWorld} {e : PlatformEnv}
variable {b c : PlatformState} {src : Addr}

theorem AdminHeader.stores
    (first : Frame AdminInput (memStore m (Tx.adminSqEntryAddr head) (BitVec.ofNat 16 head)) r)
    (second : Frame AdminInput (memStore r (Tx.adminSqEntryAddr head + 2) cmd[2]!.toBitVec) n) :
    AdminHeader head cmd m n := by
  let dst := Tx.adminSqEntryAddr head
  have ident : BusMemory.ValueAt r dst (BitVec.ofNat 16 head) :=
    fun k hk => (first _ (adminInput head (j := k) (by omega))).trans
      (memStore_getElem?_self m dst (BitVec.ofNat 16 head) (by decide) k hk)
  refine ⟨?_,?_,?_⟩
  · have low : dst.toNat + 64 ≤ 2^30 := (adminInside head).1
    have here : (dst + 2).toNat = dst.toNat + 2 := addr_sum dst 2 (by omega)
    have keep := Frame.afterWrite r (dst + 2) cmd[2]!.toBitVec
      (P := fun q => q.toNat < dst.toNat + 2) (Frame.refl _)
      (by omega) (by intro q hp lo _; omega)
    refine (ident.frame keep ?_).frame second (fun _ hk => adminInput head (by omega))
    intro k hk
    rw [addr_sum _ _ (by omega)]
    omega
  · refine (second _ (adminInput head (j := 2) (by decide))).trans ?_
    have byte := memStore_getElem?_self r (dst + 2) cmd[2]!.toBitVec (by decide) 0 (by decide)
    rw [show dst + 2 + BitVec.ofNat 64 0 = dst + 2 from BitVec.add_zero (dst + 2)] at byte
    refine byte.trans ?_
    change some (storedByte cmd[2]!.toBitVec 0) = some cmd[2]!
    simp [storedByte]
  · have start : Frame AdminData m (memStore m dst (BitVec.ofNat 16 head)) := by
      have fr := AdminData.aqWrite m head 0 (BitVec.ofNat 16 head) (by decide)
      rw [show Tx.adminSqEntryAddr head + BitVec.ofNat 64 0 = dst from BitVec.add_zero dst] at fr
      exact fr
    exact start.trans ((first.mono fun _ hp => hp.input).trans
      ((AdminData.aqWrite r head 2 cmd[2]!.toBitVec (by decide)).trans
        (second.mono fun _ hp => hp.input)))

theorem AdminHeader.ofFrame
    (fr : Frame AdminInput (memStore (memStore m (Tx.adminSqEntryAddr head) (BitVec.ofNat 16 head))
      (Tx.adminSqEntryAddr head + 2) cmd[2]!.toBitVec) n) :
    AdminHeader head cmd m n :=
  .stores (Frame.refl _) fr

variable [Kernel.Proofs.NetworkConfig]

theorem AdminHeader.publish (h : AdminHeader head cmd m b.cpu.external)
    (copy : AdminCopied w e src head b c) (hh : head < 32)
    (body : ∀ k, 4 ≤ k → k < 64 → peek b.cpu.external (src + BitVec.ofNat 64 k) = some cmd[k]!)
    (pre : Frame AdminInput c.cpu.external r)
    (post : Frame AdminInput (memStore r (Tx.adminSqEntryAddr head + 3) (cmd[3]! ||| 1).toBitVec) t) :
    AqBytes t head (wire head cmd) ∧ Frame AdminData m t := by
  obtain ⟨wireBytes,kept⟩ := copy.publishThrough hh h.id h.opcode body pre post
  exact ⟨wireBytes,h.data.trans kept⟩

end Kernel.Proofs.Direct.FlowCert
