import Kernel.Proofs.ProcRecoverySrcCopy
import Kernel.Proofs.HighCopy

namespace Kernel.Proofs.Direct.ProcRecovery.Source
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {s src off a : Addr} {n : Nat} {x y : View} {b : ByteArray} {base : Nat}

theorem Copy.caller (c : Copy s a n x y) (h : Caller s src off n x)
    (i : Input s a n) (bytes : FileBytes x.ram a b base n) (p : Present x.ram) :
    HighCopy.Caller (s-16) 0x206237 elfPhdrsAddr elfPhdrsAddr a a n y := by
  have slot : s-16+8 = s-8 := by bv_omega
  have dst : Inside Workspace elfPhdrsAddr n := h.copyArea.2.2
  have present : ∀ q, Window elfPhdrsAddr.toNat n q → (peek x.ram q).isSome :=
    fun q w => p q (.inl (dst.2.2 q w.1 w.2))
  refine ⟨⟨c.ip,?_,c.di,c.si,c.dx,h.copyArea.1,by decide,?_⟩,fun _ => c.read h i bytes,
    fun _ => c.store h present,fun _ => i.spill h,fun _ => h.copyArea.2.1,fun _ => i.separate⟩
  · rw [slot]; exact c.sp
  · rw [slot]; exact c.fetch

theorem Input.stable (i : Input s a n) : HighCopy.Stable (fun _ => False) a n := by
  intro k hk dma
  have area : HighCert.Modules (a + bump k) := i.area.byte k hk
  unfold HighCert.Modules at area
  unfold HighCert.Dma at dma
  omega

theorem transfer (h : Caller s src off n x) (c : Copy s a n x y)
    (i : Input s a n) (bytes : FileBytes x.ram a b base n) (p : Present x.ram) :
    HighCert.Cert (HighCopy.cost n + 5) y (Copied s a n x) := by
  have dst : Inside Inputs elfPhdrsAddr n := h.copyArea.2.2.mono fun _ => .inl
  have call := HighCopy.memcpy (c.caller h i bytes p) i.stable (HighCopy.input_stable dst)
  exact call.bind fun _ post => HighCert.Cert.ofDirect (finishCopy h c i post)

end Kernel.Proofs.Direct.ProcRecovery.Source
