import Kernel.Proofs.PrepMemoryFileTable
import Kernel.Proofs.PrepMemoryFields

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open LoaderSpan PrepMap
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m : Ram} {i : Nat}
variable {a : Addr} {b : ByteArray}

def pastService (w : InitialWorld) (a : Addr) : Bool :=
  condHolds 3 (cmpSpec (a.setWidth 32) ((bump (0x900000+w.elfService.size)).setWidth 32))

def beforeTools (w : InitialWorld) (l : Loader) : Bool :=
  condHolds 2 (cmpSpec (spanHi ⟨source l 3,w.elfController.size⟩) 0xb00001)

theorem low_bump_value (n : Nat) (bound : n < 2^32) :
    ((bump n).setWidth 32).toNat = n := by
  rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt bound]

theorem service_check (hw : valid w) (src : Module l w m i a b) (idx : i = 1 ∨ i = 3)
    (over : pastService w (source l i) = false) :
    condHolds 7 (cmpSpec (spanHi ⟨source l i,b.size⟩) 0x900000) = false := by
  have size := hw.1.serviceElfValid.2.1
  have sep := src.service idx
  change 0x900000+w.elfService.size ≤ a.toNat ∨ a.toNat+b.size ≤ 0x900000 at sep
  have lo : (a.setWidth 32).toNat = a.toNat := spanLo_value src.safe
  rw [source_eq src,pastService,PrepParams.cmp_jae,lo,low_bump_value _ (by omega),
    decide_eq_false_iff_not] at over
  rw [source_eq src,PrepParams.cmp_ja,spanHi_value src.safe,decide_eq_false_iff_not]
  exact Nat.not_lt_of_le (sep.resolve_left over)

theorem tools_check (hw : valid w) (loader : l.Valid w e m) (over : beforeTools w l = false) :
    condHolds 2 (cmpSpec ((source l 3).setWidth 32)
      ((bump (0xb00000+w.elfTools.size)).setWidth 32)) = false := by
  obtain ⟨a,src⟩ := LoaderSpan.controller loader
  have size := hw.1.toolsElfValid.2.1
  have sep := src.tools rfl
  change 0xb00000+w.elfTools.size ≤ a.toNat ∨ a.toNat+w.elfController.size ≤ 0xb00000 at sep
  have lo : (a.setWidth 32).toNat = a.toNat := spanLo_value src.safe
  rw [beforeTools,source_eq src,PrepParams.cmp_jb,spanHi_value src.safe,decide_eq_false_iff_not] at over
  change ¬ a.toNat+w.elfController.size < 0xb00001 at over
  rw [source_eq src,PrepParams.cmp_jb,lo,low_bump_value _ (by omega),decide_eq_false_iff_not]
  omega

theorem service_end (hw : valid w) :
    ((bump w.elfService.size + 0x900000).setWidth 32).setWidth 64 =
      bump (0x900000+w.elfService.size) := by
  have sz := hw.1.serviceElfValid.2.1
  have add : bump w.elfService.size + 0x900000 = bump (0x900000+w.elfService.size) := by
    rw [bump,bump,BitVec.ofNat_add,BitVec.add_comm]
    rfl
  rw [add]
  apply BitVec.setWidth_setWidth_eq_self
  change (bump (0x900000+w.elfService.size)).toNat < 2^32
  rw [bump,addr_nat (by omega)]
  omega

theorem tools_end (hw : valid w) :
    (((bump w.elfTools.size).setWidth 32) + 0xb00000).setWidth 64 =
      bump (0xb00000+w.elfTools.size) := by
  have sz := hw.1.toolsElfValid.2.1
  have lo : (bump w.elfTools.size).setWidth 32 = BitVec.ofNat 32 w.elfTools.size :=
    field_value _
  rw [lo,BitVec.add_comm]
  change (BitVec.ofNat 32 0xb00000 + BitVec.ofNat 32 w.elfTools.size).setWidth 64 = _
  rw [← BitVec.ofNat_add]
  exact widen_size _ (by omega)

end Kernel.Proofs.Direct.PrepMemory
