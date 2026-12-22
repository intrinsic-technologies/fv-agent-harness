import Kernel.Proofs.ProcRecoveryLoadTransfer

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure FillCall (i : Fin 16) (s done d count : Addr) (z t : View) : Prop where
  call : HighCopy.FillCaller (s-128) 0x206396 (HighCopy.kva d) d count.toNat t
  zero : t.regs[6] = 0
  bp : t.regs[5] = s
  proc : t.regs[12] = Transport.proc .pinned i
  progress : t.regs[15] = done
  bytes : t.regs[13] = count
  mem : t.ram = pushed s 0x206396 z.ram

variable {i : Fin 16} {s src info va done len filesz d count : Addr}
  {x y z t u : View} {w : InitialWorld} {D : Addr → Prop}

theorem Clipped.fillBytes (a : Clipped i s done len va filesz y z)
    (fill : filesz.toNat ≤ done.toNat) : z.regs[13] = copyCount va len filesz done := by
  unfold copyCount
  exact a.bytes.trans (ite_eq_left ((zero_fill_iff filesz done).mpr fill)).symm

theorem fillCall (h : Caller i s src info x) (a : Clipped i s done len va filesz y z)
    (fill : filesz.toNat ≤ done.toNat) (size : z.regs[13] = count)
    (dst : Destination i (physical i (done+va)) count.toNat) (back : UserRun.SlotBacked y.ram i) :
    Cert 9 z (FillCall i s done (physical i (done+va)) count z) := by
  have pc : z.pc = 0x206370 := by rw [a.pc,ite_eq_left fill]
  have saved := a.toBase.returnSlot
  have sp : s-128#64+8#64 = s-120 := by bv_omega
  have hi := beq_eq_false_iff_ne.mpr dst.shift
  have mem := h.scratchBack (a.frame.trans (h.scratchFrame z.ram 0x206396)) back
  apply Cert.atPc pc
  direct_step ip206370
  reg_step ip206373 with [a.pa]
  reg_step ip206377 with [hi]
  reg_step ip206381 with [a.pa]
  reg_step ip206385 with [hi]
  reg_step ip206388 with [hi,a.pa]
  direct_step ip20638c
  direct_step ip20638e
  direct_call ip206391 to 0x206ef0 return 0x206396
  · rw [saved]; exact h.stackArea 120 8 (by decide) (by decide)
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,fun _ => dst.high,?_,h.stackArea 128 16 (by decide) (by decide),
    by decide,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · simp [saved,sp]
  · simp [HighCopy.kva,BitVec.add_comm]
    rw [BitVec.add_comm va done]
    exact (Form.test_equal _ _).trans hi
  · simpa [bump] using size
  · simpa [saved,pushed] using (dst.store mem).present
  · simp [sp,saved,word64_at]
  · simp [Form.xor_self]
  · simpa using a.bp
  · simpa using a.proc
  · simpa using a.progress
  · simpa using size
  · simp [saved,pushed]

theorem fillReturn (c : FillCall i s done d count z t)
    (post : HighCopy.FillPost (s-128) 0x206396 (HighCopy.kva d) d count.toNat t u) :
    Cert 5 u (fun r => CopyHead i s (done+count) r ∧ r.ram = u.ram) := by
  have sp : u.regs[4] = s-112 := by rw [post.sp]; bv_omega
  apply Cert.atPc post.pc
  direct_step ip206396
  apply stepBack
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,rfl,?_⟩
  · simpa using sp
  · simpa using (post.regs 5 (by decide) (by decide)).trans c.bp
  · simpa using (post.regs 12 (by decide) (by decide)).trans c.proc
  · simpa using (post.regs 15 (by decide) (by decide)).trans c.progress
  · simpa using (post.regs 13 (by decide) (by decide)).trans c.bytes

def fillCost (count : Addr) := 9 + (Fill.cost count.toNat + 5)

theorem fill (hw : valid w) (h : Caller i s src info x) (a : Clipped i s done len va filesz y z)
    (zero : filesz.toNat ≤ done.toNat)
    (dst : Destination i (physical i (done+va)) (copyCount va len filesz done).toNat)
    (back : UserRun.SlotBacked y.ram i) :
    let n := copyCount va len filesz done
    HighCert.PublicTrack w D (journal i) (fillCost n) z
      (fun r => Progress i s (done+n) y r ∧ Bytes r.ram (physical i (done+va)).toNat n.toNat
        (fun _ => 0)) := by
  dsimp only [fillCost]
  refine (HighCert.PublicTrack.ofDirect (fillCall h a zero (a.fillBytes zero) dst back)).bind
    fun t c => ?_
  refine (HighCert.PublicTrack.memset c.call (dst.offKey hw) (D := D) (J := journal i)
    (fun k hk => dst.log k hk _)).bind fun u post => ?_
  refine HighCert.PublicTrack.ofDirect ((fillReturn c post).weaken ?_)
  rintro r ⟨head,mem⟩
  refine ⟨⟨head,?_⟩,?_⟩
  · rw [mem]
    exact transfer h dst a.frame c.mem post.frame post.keep back
  · rw [mem]
    have zeroByte : Fill.value t = 0 := by rw [Fill.value,c.zero]; rfl
    simpa only [zeroByte] using post.filled

end Kernel.Proofs.Direct.ProcRecovery.Load
