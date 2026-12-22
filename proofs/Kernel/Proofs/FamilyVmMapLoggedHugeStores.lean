import Kernel.Proofs.FamilyVmJournal
import Kernel.Proofs.FamilyVmMapLoggedStores
import Kernel.Proofs.UserImageRunMapHuge
import Kernel.Proofs.UserImageRunMapHugeValues
import Kernel.Proofs.FamilyForkTameLeaves

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

section huge
open Kernel.Proofs.Direct.SlotModel.UserImage
open Kernel.Proofs.Direct.UserAlloc (cursor2M cursor2M_nat)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
variable {s : Fin 16} {i : Nat} {ret : Addr} {x : View}

theorem Checked.SlotModel.UserImage.huge_save (h : MappedCall s ret x) (ip : x.pc = 0x207930)
    (va : x.regs[6] = cursor2M i) (hi : i < hugePages s) : Journal.Cert 15 x (HugeSaved s i x) := by
  have lim := Nat.lt_of_lt_of_le hi (hugePages_bound s)
  have fall (old : StatusFlags) (of af : Bool) :
      condHolds 4#4 (shrSpec old of af 33 (cursor2M i)).2 = false := arena_test lim
  have sp : x.regs[4] = 0x123feb8#64 := h.sp
  apply AvoidCert.atPc ip
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207930 rfl unchanged) with [va]
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207933 rfl unchanged) with [va]
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207937 rfl unchanged) with []
  refine AvoidCert.jcc32 (mark _ _ SlotModel.UserImage.ip20793e rfl unchanged) 0x207a66 0x207944
    (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [fall,Bool.false_eq_true,↓reduceIte]
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207944 rfl unchanged) with [va]
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207946 rfl unchanged) with
    [Direct.PrepMemory.andImm32,Direct.UserAlloc.and_value,va]
  refine AvoidCert.jcc32 (mark _ _ SlotModel.UserImage.ip20794c rfl unchanged) 0x207a66 0x207952
    (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [huge_aligned lim,Bool.false_eq_true,↓reduceIte]
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207952 rfl unchanged) with [sp]
  all_goals first
    | (slot_guard []; done)
    | exact stackAvoid (by decide +kernel) (by decide +kernel)
    | skip
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207953 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207956 rfl unchanged) with []
  all_goals first
    | (slot_guard []; done)
    | exact stackAvoid (by decide +kernel) (by decide +kernel)
    | skip
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip207958 rfl unchanged) with []
  all_goals first
    | (slot_guard []; done)
    | exact stackAvoid (by decide +kernel) (by decide +kernel)
    | skip
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip20795a rfl unchanged) with []
  all_goals first
    | (slot_guard []; done)
    | exact stackAvoid (by decide +kernel) (by decide +kernel)
    | skip
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip20795c rfl unchanged) with []
  all_goals first
    | (slot_guard []; done)
    | exact stackAvoid (by decide +kernel) (by decide +kernel)
    | skip
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip20795e rfl unchanged) with []
  all_goals first
    | (slot_guard []; done)
    | exact stackAvoid (by decide +kernel) (by decide +kernel)
    | skip
  slot_avoid_step (mark _ _ SlotModel.UserImage.ip20795f rfl unchanged) with []
  all_goals first
    | (slot_guard []; done)
    | exact stackAvoid (by decide +kernel) (by decide +kernel)
    | skip
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp
  · simp [h.proc]
  · simp [va]
  · intro j hj free
    simp at free
    simp (disch := omega)
  · simp [hugeSaved]

end huge

section install
open SlotModel.UserAlloc (WritePost install2M leaf_workspace counter_workspace installed addMem64)
variable {s : Fin 16} {x : View} {d : Nat} {j : Fin 512}

theorem Checked.SlotModel.UserAlloc.map2M (pc : x.pc = 0x207a40)
    (arg : x.regs[15] = Transport.proc KernelLinkMap.pinned s)
    (hd : d < 32) (dest : x.regs[14] + (x.regs[3] <<< 3) = SlotMap.cell s (35+d) j)
    (base : x.regs[12] = SlotMap.base2M s d j)
    (fit : SlotMap.offset2M d j + hugePageSize ≤ hugeBytes s) :
    Journal.Cert 3 x (WritePost s (35+d) j (SlotMap.base2M s d j ||| 0xe7) install2M 12 0x207a56 x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207a40 rfl Mx.unchanged) with [base]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207a47 rfl Mx.unchanged) with [dest]
  all_goals first
    | exact leaf_workspace s (by omega) (by omega) j
    | exact cellAvoid s (by omega) j (by decide)
    | skip
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207a4b rfl Mx.unchanged)
    with [addMem64,Direct.UserAlloc.addMem64,arg]
  all_goals first
    | exact counter_workspace s
    | exact countAvoidAny s _
    | skip
  apply AvoidCert.done
  refine ⟨rfl,?_,?_⟩
  · intro k hk ne
    simp at ne
    simp [Ne.symm ne]
  · exact installed s hd j fit install2M _

end install

end Kernel.Proofs.Registry.PC.Journal

theorem Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserCopy.popBX
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed pc (Kernel.Proofs.Direct.Form.pop 0x5b) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.popBX h

theorem Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserCopy.pop12
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 1) (Kernel.Proofs.Direct.Form.popX 0x41 0x5c) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop12 h

theorem Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserCopy.pop13
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 3) (Kernel.Proofs.Direct.Form.popX 0x41 0x5d) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop13 h

theorem Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserCopy.pop14
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 5) (Kernel.Proofs.Direct.Form.popX 0x41 0x5e) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop14 h

theorem Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserCopy.pop15
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 7) (Kernel.Proofs.Direct.Form.popX 0x41 0x5f) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop15 h

theorem Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserCopy.popBP
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 9) (Kernel.Proofs.Direct.Form.pop 0x5d) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.popBP h

theorem Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.UserCopy.returnSite
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 10) (Kernel.Proofs.Direct.Form.ret) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.returnSite h

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

registry_journal SlotModel.UserImage.HugeSaved.check
registry_journal SlotModel.UserImage.HugeChecked.test
registry_journal SlotModel.UserImage.huge_lookup
registry_journal SlotModel.UserImage.HugeTested.prepare
registry_journal SlotModel.UserImage.HugeEffects.finish
registry_journal SlotModel.UserImage.HugeTested.hit
registry_journal SlotModel.UserImage.HugeTested.hit_exact
registry_journal SlotModel.UserImage.HugeZeroCall.install
registry_journal SlotModel.UserImage.HugeZeroCall.publish
registry_journal SlotModel.HighCopy.huge_args
registry_journal SlotModel.HighCopy.huge_tail

end Kernel.Proofs.Registry.PC.Journal
