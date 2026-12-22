import Harness.Proofs.SpecSupport.Images.Service
import Harness.Proofs.Startup.Entry

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.Witness
open JobChannel.Startup Kernel.Spec.Elf

namespace Synthetic

def crt : List UInt8 :=
  Startup.clear ++ Startup.load ++ Startup.vector ++ Startup.round ++
    [0xe8,0x7e,0x49,0,0] ++ Startup.status ++ Startup.number ++ Startup.trap

def Entry (img : ByteArray) : Prop :=
  ValidUserElf img ∧ elfEntry img = 0x100000000 ∧
    (parsePhdr img 0).pFlags = 5 ∧ (parsePhdr img 0).pVaddr = 0x100000000 ∧
    (parsePhdr img 0).pFilesz = 0x26d6b ∧ (parsePhdr img 0).pOffset = 0x1000 ∧
    (∀ i : Fin crt.length, baByte img (0x1000 + i.val) = crt[i.val])

theorem entryOf {img : ByteArray} (r : ∀ n, baByte img n = atOffset n)
    (sz : img.size = count) : Entry img := by
  have heads : baU16LE img 56 = 4 := by
    simp only [baU16LE,r]
    decide +kernel
  unfold Entry ValidUserElf elfEntry elfPhCount
  rw [heads]
  simp only [parsePhdr,elfPhOff,baU64LE,baU32LE,baU16LE,r,sz]
  clear heads r sz img
  decide +kernel

theorem startup : Entry image := entryOf byte size

end Synthetic

theorem synthetic_valid : ValidUserElf synthetic := Synthetic.startup.1

end JobChannel.HTTPS.Agent.Witness
