import Harness.Proofs.Broker.Arena

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer

namespace Binary

structure CheckedFile (img : ByteArray) : Prop where
  file : BinaryFile img
  writers : Writers img
  transfer : transferCode.found img
  readers : Readers img
  crypto : CryptoText img
  init : initCode.found img

instance (img : ByteArray) : Decidable (CheckedFile img) :=
  decidable_of_iff (BinaryFile img ∧ Writers img ∧ transferCode.found img ∧
    Readers img ∧ CryptoText img ∧ initCode.found img)
    ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun g =>
      ⟨g.file,g.writers,g.transfer,g.readers,g.crypto,g.init⟩⟩

end Binary
end JobChannel.Broker.Linked
