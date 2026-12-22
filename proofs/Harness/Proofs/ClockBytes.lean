import Harness.Spec.Platform.BusChunks
import X86Proofs.Lift.Literal
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
namespace JobChannel.HTTPS.Agent.Low.VmClock

theorem bytes206da0 : Slice 0x206da0 [0x48,0xc7,0xc0,0xea,0xff,0xff,0xff] :=
  ⟨by decide, by decide, by kernel_rfl⟩

theorem bytes206da7 : Slice 0x206da7 [0x48,0x83,0xfe,0x01] :=
  ⟨by decide, by decide, by kernel_rfl⟩

theorem bytes206dab : Slice 0x206dab [0x0f,0x87,0x9f,0x00,0x00,0x00] :=
  ⟨by decide, by decide, by kernel_rfl⟩

theorem bytes206e50 : Slice 0x206e50 [0xc3] :=
  ⟨by decide, by decide, by kernel_rfl⟩

end JobChannel.HTTPS.Agent.Low.VmClock
