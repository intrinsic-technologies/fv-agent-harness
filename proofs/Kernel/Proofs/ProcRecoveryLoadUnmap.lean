import Kernel.Proofs.ProcRecoveryLoadCaller
import Kernel.Proofs.ProcRecoveryPresent
import Kernel.Proofs.RoleLoaderUnmap

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Guarantees
open Kernel.Spec.World Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {s ret src info : Addr} {x u : View}
variable {w : InitialWorld} {r : RoleLoader.Role}

theorem descriptorAfter (c : RoleLoader.ElfCall i s ret x u)
    (low : 0x123fe40 ≤ s.toNat) (afterSp : s.toNat+96 ≤ src.toNat)
    (high : src.toNat+24 ≤ 0x123fff8) :
    Frame (Window src.toNat 24) x.ram u.ram := by
  have := UserMap.count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  refine c.frame.mono ?_
  intro p a
  unfold Window at a
  unfold RoleLoader.OutsideUnmap UserMap.leaves Window
  omega

theorem validAfter (c : RoleLoader.ElfCall i s ret x u)
    (low : 0x123fe40 ≤ s.toNat) (stack : s.toNat+96 ≤ info.toNat)
    (dest : info.toNat+20 ≤ src.toNat) (high : src.toNat+24 ≤ 0x123fff8)
    (valid : ValidatedElf x.ram (elfSrcSize x.ram src) info) :
    ValidatedElf u.ram (elfSrcSize u.ram src) info := by
  have desc := descriptorAfter c low (by omega) high
  rw [size_frame desc (by omega) (by omega)]
  have := UserMap.count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  refine validated_frame valid (c.frame.mono ?_) (c.frame.mono ?_) (by omega) (by omega)
  · intro p a
    unfold scratch Window at a
    unfold RoleLoader.OutsideUnmap UserMap.leaves Window
    omega
  · intro p a
    unfold Window at a
    unfold RoleLoader.OutsideUnmap UserMap.leaves Window
    omega

theorem fromElfCall (c : RoleLoader.ElfCall i s ret x u)
    (source : x.regs[6] = src) (infoArg : x.regs[2] = info)
    (low : 0x123fe40 ≤ s.toNat) (stack : s.toNat+96 ≤ info.toNat)
    (dest : info.toNat+20 ≤ src.toNat) (high : src.toNat+24 ≤ 0x123fff8)
    (valid : ValidatedElf x.ram (elfSrcSize x.ram src) info)
    (layout : UserMap.LayoutWords x.ram) (slot : UserRun.SlotBacked x.ram i)
    (present : Present u.ram) : Caller i s src info u := by
  have := UserMap.count_nat i
  have := SlotInit.bounds i 3 (by decide)
  refine ⟨c.pc,c.rsp,c.fetch,c.procArg,c.source.trans source,c.info.trans infoArg,
    low,by omega,dest,high,validAfter c low stack dest high valid,layout.frame (c.frame.mono ?_),
    UserState.Tree.of_installed c.installed,slot.frame (c.frame.mono ?_),present⟩
  · intro p a
    unfold UserMap.layoutArea Window at a
    unfold RoleLoader.OutsideUnmap UserMap.leaves Window
    omega
  · intro p a
    have bound : 47 * 2^30 ≤ p.toNat := Nat.le_trans (c6iMetalLayout_slotBounds i).1 a.1
    unfold RoleLoader.OutsideUnmap UserMap.leaves Window
    omega

theorem moduleAfter (c : RoleLoader.ElfCall i s ret x u) (h : Caller i s src info u)
    (stack : s.toNat+96 ≤ info.toNat) (d : Source.Module w r src x.ram) :
    Source.Module w r src u.ram := by
  have := h.low
  have := h.dest
  have := h.high
  refine d.frame (c.frame.mono ?_) (descriptorAfter c h.low (by omega) h.high) (by omega) (by omega)
  intro p a
  have := UserMap.count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  have region := RoleLoader.region_area r p a
  unfold RoleLoader.Area at region
  unfold RoleLoader.OutsideUnmap UserMap.leaves Window
  omega

theorem bootCall (pc : x.pc = 0x2016d0) (sp : x.regs[4] = 0x123ff48)
    (fetch : memLoad x.ram 0x123ff48 64 = 0x2016c0)
    (arg : x.regs[7] = RoleLoader.proc i) (source : x.regs[6] = 0x123ff68)
    (infoArg : x.regs[2] = 0x123ff50)
    (valid : ValidatedElf x.ram (elfSrcSize x.ram 0x123ff68) 0x123ff50)
    (image : Source.Module w r 0x123ff68 x.ram)
    (layout : UserMap.LayoutWords x.ram) (tree : UserState.Tree x.ram i)
    (cur : memLoad x.ram 0x20d1f0 32 = 0xffffffff)
    (slot : UserRun.SlotBacked x.ram i) (present : Present x.ram) :
    Cert 131112 x (fun u => RoleLoader.ElfCall i 0x123fef0 0x2016c0 x u ∧
      Caller i 0x123fef0 0x123ff68 0x123ff50 u ∧ Source.Module w r 0x123ff68 u.ram) := by
  have call := RoleLoader.boot_elf pc sp fetch arg layout tree cur
  refine (directPresent call present).weaken ?_
  rintro u ⟨c,p⟩
  have h := fromElfCall c source infoArg (by decide) (by decide) (by decide) (by decide)
    valid layout slot p
  exact ⟨c,h,moduleAfter c h (by decide) image⟩

end Kernel.Proofs.Direct.ProcRecovery.Load
