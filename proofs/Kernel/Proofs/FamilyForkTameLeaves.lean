import Kernel.Proofs.FamilyForkTameRule
import Kernel.Proofs.SlotStackCert
import Kernel.Proofs.UserImageRunSlot

namespace Kernel.Proofs.Direct.SlotModel.ForkTame
open X86 X86.Machine X86Proofs Kernel.Spec
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.SlotModel.StackCopy (tame_auto mxField_rfl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem rxByte {bytes : List UInt8}
    (enc : Encoded KernelLinkMap.pinned.rxCopyEntryPc bytes)
    (h : 0 < bytes.length) : bytes[0]? = some 0x55 := by
  have first := congrArg (fun bs : List UInt8 => bs[0]?) enc.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using h :
    0 < (List.range bytes.length).length),List.getElem_range,Option.map_some] at first
  exact first.symm.trans (by decide +kernel)

theorem stampSite {pc : Kernel.Proofs.Direct.Addr} {op : Kernel.Proofs.Direct.Form}
    (site : SlotModel.Site pc op)
    (first : (match op.bytes with | b :: _ => b != 0x55 | [] => false) = true)
    (book : (fun s => Kernel.Proofs.Direct.SlotModel.StackCopy.mxField (op.book s)) =
      Kernel.Proofs.Direct.SlotModel.StackCopy.mxField)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed pc op :=
  ⟨⟨site,stable⟩,(tame_auto site first book).1⟩

theorem stampSiteRX {pc : Kernel.Proofs.Direct.Addr} {op : Kernel.Proofs.Direct.Form}
    (site : SlotModel.Site pc op)
    (first : (match op.bytes with | b :: _ => b != 0x55 | [] => false) = true)
    (book : (fun s => Kernel.Proofs.Direct.SlotModel.StackCopy.mxField (op.book s)) =
      Kernel.Proofs.Direct.SlotModel.StackCopy.mxField)
    (stable : ∀ s : X86.State Unit, (op.book s).MXCSR = s.MXCSR) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped pc op :=
  by
    refine ⟨stampSite site first book stable,?_⟩
    rintro rfl
    have enc := site.bytes
    cases hb : op.bytes with
    | nil => rw [hb] at first; exact Bool.false_ne_true first
    | cons b rest =>
      rw [hb] at first enc
      have eq := rxByte enc (by simp)
      simp at eq
      subst b
      exact Bool.false_ne_true first

end Kernel.Proofs.Direct.SlotModel.ForkTame

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.popBX
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped pc (Kernel.Proofs.Direct.Form.pop 0x5b) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX (Kernel.Proofs.Direct.SlotModel.UserCopy.popBX h) rfl rfl
    Kernel.Proofs.Registry.PC.Mx.unchanged

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop12
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped (pc + 1) (Kernel.Proofs.Direct.Form.popX 0x41 0x5c) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX (Kernel.Proofs.Direct.SlotModel.UserCopy.pop12 h) rfl rfl
    Kernel.Proofs.Registry.PC.Mx.unchanged

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop13
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped (pc + 3) (Kernel.Proofs.Direct.Form.popX 0x41 0x5d) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX (Kernel.Proofs.Direct.SlotModel.UserCopy.pop13 h) rfl rfl
    Kernel.Proofs.Registry.PC.Mx.unchanged

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop14
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped (pc + 5) (Kernel.Proofs.Direct.Form.popX 0x41 0x5e) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX (Kernel.Proofs.Direct.SlotModel.UserCopy.pop14 h) rfl rfl
    Kernel.Proofs.Registry.PC.Mx.unchanged

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop15
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped (pc + 7) (Kernel.Proofs.Direct.Form.popX 0x41 0x5f) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX (Kernel.Proofs.Direct.SlotModel.UserCopy.pop15 h) rfl rfl
    Kernel.Proofs.Registry.PC.Mx.unchanged

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.popBP
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped (pc + 9) (Kernel.Proofs.Direct.Form.pop 0x5d) :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX (Kernel.Proofs.Direct.SlotModel.UserCopy.popBP h) rfl rfl
    Kernel.Proofs.Registry.PC.Mx.unchanged

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.returnSite
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Direct.SlotModel.ForkTame.Stamped (pc + 10) Kernel.Proofs.Direct.Form.ret :=
  Kernel.Proofs.Direct.SlotModel.ForkTame.stampSiteRX (Kernel.Proofs.Direct.SlotModel.UserCopy.returnSite h) rfl rfl
    Kernel.Proofs.Registry.PC.Mx.unchanged

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.popBX
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed pc (Kernel.Proofs.Direct.Form.pop 0x5b) :=
  (Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.popBX h).toSite

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop12
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 1) (Kernel.Proofs.Direct.Form.popX 0x41 0x5c) :=
  (Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop12 h).toSite

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop13
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 3) (Kernel.Proofs.Direct.Form.popX 0x41 0x5d) :=
  (Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop13 h).toSite

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop14
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 5) (Kernel.Proofs.Direct.Form.popX 0x41 0x5e) :=
  (Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop14 h).toSite

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.pop15
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 7) (Kernel.Proofs.Direct.Form.popX 0x41 0x5f) :=
  (Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.pop15 h).toSite

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.popBP
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 9) (Kernel.Proofs.Direct.Form.pop 0x5d) :=
  (Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.popBP h).toSite

theorem Kernel.Proofs.Direct.SlotModel.ForkTame.Checked.SlotModel.UserCopy.returnSite
    {pc : Kernel.Proofs.Direct.Addr} (h : Kernel.Proofs.Direct.UserCopy.PopSites pc) :
    Kernel.Proofs.Registry.PC.Site Kernel.Proofs.Registry.PC.Mx.Fixed (pc + 10) Kernel.Proofs.Direct.Form.ret :=
  (Kernel.Proofs.Direct.SlotModel.ForkTame.CopySite.returnSite h).toSite
