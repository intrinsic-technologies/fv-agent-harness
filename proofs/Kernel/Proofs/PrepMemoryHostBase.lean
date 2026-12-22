import Kernel.Proofs.PrepMemoryWorkspace
import Kernel.Proofs.PrepRamPool
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m r : Ram}

abbrev HighBank (m : Ram) := Backed m ⟨0x100000000,0x3f00000000⟩

theorem Files.high (h : Files w l e m x) (back : HighBank m) : HighBank x.ram := by
  intro p hp
  have lo : 0x100000000 ≤ p.toNat := hp.1
  change (peek x.ram p).isSome = true
  rw [h.image p (.inr (by omega))]
  exact back p hp

theorem Files.layout (h : Files w l e m x) (base : WordAt m 0x20d000 0x100000000) :
    WordAt x.ram 0x20d000 0x100000000 := by
  apply base.frame h.image
  intro i hi
  left
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

theorem Files.key_spill (h : Files w l e r x)
    (sp : y.regs[4] = 0x123fef0) (regs : KeepsRegs [0,1,2,4,6,7,12,13] x.regs y.regs)
    (ram : y.ram = memStore x.ram 0x123ffa0 (bump (w.payload 3).size)) :
    Files w l e r y ∧ KeySaved w y.ram := by
  refine ⟨h.spill sp regs _ ram (by decide) (by decide),?_⟩
  rw [KeySaved,ram,word64_at]

theorem host_branch (hw : valid w) (ip : x.pc = 0x20abbf) (h : Files w l e m x) :
    PrepCert.Cert w l 4 x (fun y =>
      y.pc = (if (w.payload 3).size = 0 then 0x20ac2c else 0x20abcb) ∧
      Files w l e m y ∧ KeySaved w y.ram) := by
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  apply PrepCert.Cert.atPc ip
  prep_step ip20abbf with [h.bp]
  · exact PrepRam.stack_read h.bank (by decide) (by decide)
  prep_step ip20abc2 with [h.bp]
  · exact PrepRam.stack_store h.bank (by decide) (by decide)
  · exact PrepRam.stack_permit _ (by decide) (by decide)
  prep_step ip20abc6
  prep_jcc ip20abc9 to 0x20ac2c else 0x20abcb
  refine .done ⟨?_,h.key_spill ?_ ?_ ?_⟩
  · obtain ⟨len,sz,_⟩ := key_length hw
    simpa [form] using size_test h.slots.hostSize (by omega) 0x20ac2c 0x20abcb
  · simpa using h.sp
  · intro j hj keep
    have ne : j ≠ 0 := by simp at keep; exact keep.1
    simp [Ne.symm ne]
  · simpa using congrArg (fun v : Addr => memStore x.ram 0x123ffa0 v) h.slots.hostSize

theorem pool_address (base : WordAt m 0x20d000 0x100000000)
    (ip : x.pc = 0x20abcb) (h : Files w l e m x) (key : KeySaved w x.ram) :
    PrepCert.Cert w l 7 x (fun y => y.pc = 0x20abed ∧ y.regs[12] = 0xffff800100000000 ∧
      Files w l e m y ∧ KeySaved w y.ram) := by
  have value := (h.layout base).read
  simp at value
  apply PrepCert.Cert.atPc ip
  prep_step ip20abcb with [value]
  · exact bank_read h.bank (by decide) (by decide) (.inl (by decide))
  prep_step ip20abd2 with [value]
  prep_step ip20abd5
  prep_step ip20abd9
  prep_step ip20abe3
  prep_step ip20abe6
  prep_step ip20abe9
  refine .done ⟨rfl,?_,⟨?_,?_,?_,?_,?_,h.slots,h.image,h.bank⟩,key⟩
  · simp
    exact (Form.test_equal _ _).trans rfl
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

end Kernel.Proofs.Direct.PrepMemory
